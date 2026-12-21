import AstraLive.Tensor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

def signOf (b : Bool) : ℝ := if b then -1 else 1

def bias (u : Slot r → Bool) := (∑ i, signOf (u i)) / (((2:ℕ):ℝ)*r)

def mixed (u : Slot r → Bool) := r / (((2:ℕ):ℝ)*((r:ℝ)-1)) * (1 - bias u ^ 2)

def alter (j : ℝ) (u : Slot r → Bool) := localProb u * (1 + j * mixed u)

theorem ranges (hr : 2 ≤ r) (u : Slot r → Bool) :
    |bias u| ≤ 1 ∧ 0 ≤ mixed u ∧ mixed u ≤ 1 := by
  have h : (2:ℝ) ≤ r := by exact_mod_cast hr
  have b : |bias u| ≤ 1 := by
    rw [bias,Nat.cast_ofNat,abs_div,abs_of_pos (show (0:ℝ) < 2*r by linarith),div_le_iff₀ (by linarith)]
    apply (abs_sum_le_sum_abs _ _).trans
    simp [signOf,apply_ite abs]
  refine ⟨b, ?_⟩
  have hs : bias u ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (bias u)]
  rw [mixed,Nat.cast_ofNat]
  have hm : 0 < 2*((r:ℝ)-1) := by linarith
  constructor
  · exact mul_nonneg (div_nonneg (by linarith) hm.le) (by linarith)
  rw [div_mul_eq_mul_div,div_le_iff₀ hm]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sq_nonneg (bias u))]

theorem alter_sym (j : ℝ) (σ : Equiv.Perm (Slot r)) (u : Slot r → Bool) :
    alter j (u ∘ σ) = alter j u := by
  unfold alter mixed bias
  rw [local_sym]
  simp only [Function.comp_apply,Equiv.sum_comp σ (fun i => signOf (u i))]

theorem alter_flip (j : ℝ) (u : Slot r → Bool) :
    alter j (fun i => !(u i)) = alter j u ∧ bias (fun i => !(u i)) = -bias u := by
  have s (b : Bool) : signOf (!b) = - signOf b := by cases b <;> simp [signOf]
  have e : bias (r := r) (fun i => !(u i)) = -bias u := by
    simp [bias,s,sum_neg_distrib,neg_div]
  exact ⟨by rw [alter,alter,local_flip,mixed,mixed,e,neg_sq],e⟩

theorem moments {I : Type} [Fintype I] (p X : I → ℝ) (t : ℝ) :
    HasDerivAt (fun u => ∑ i, p i * exp (u * X i))
      (∑ i, p i * X i * exp (t * X i)) t := by
  have hterm (i : I) : HasDerivAt (fun u : ℝ => p i * exp (u * X i))
      (p i * X i * exp (t * X i)) t := by
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using
      ((hid.mul_const (X i)).exp.const_mul (p i))
  exact HasDerivAt.fun_sum (A := fun i u => p i * exp (u * X i)) (fun i _ => hterm i)

private theorem second {I : Type} [Fintype I] (p X : I → ℝ) (a b : ℝ) (hr : 2 ≤ r)
    (e : ∀ t, (∑ i, p i * exp (t * X i)) = (a*exp (2*t)+b*exp (-2*t))^r) :
    (∑ i, p i * X i ^ 2) = 4*r*(a+b)^(r-1)*(a+b) +
      4*r*((r:ℝ)-1)*(a-b)^2*(a+b)^(r-2) := by
  let f := fun t : ℝ => a*exp (2*t)+b*exp (-2*t)
  let g := fun t : ℝ => 2*a*exp (2*t)-2*b*exp (-2*t)
  have df (t) : HasDerivAt f (g t) t := by
    convert ((((hasDerivAt_id' t).const_mul 2).exp.const_mul a).add
      (((hasDerivAt_id' t).const_mul (-2)).exp.const_mul b)) using 1
    dsimp [g]; ring
  have dg : HasDerivAt g (4*(a+b)) 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul 2).exp.const_mul (2*a)).sub
      (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp.const_mul (2*b))) using 1
    simp; ring
  have h : (fun t => ∑ i, p i * exp (t * X i)) = fun t => f t ^ r := funext e
  have hh : (fun t => ∑ i, p i * X i * exp (t * X i)) =
      fun t => (r:ℝ) * f t ^ (r-1) * g t := by
    funext t
    have z := moments p X t
    rw [h] at z
    exact z.unique ((df t).fun_pow r)
  have w := moments (fun i => p i * X i) X 0
  rw [hh] at w
  have eq := w.unique ((((df 0).fun_pow (r-1)).const_mul (r:ℝ)).fun_mul dg)
  simp only [zero_mul,exp_zero,mul_one, mul_assoc,← sq] at eq
  simp only [f,g,mul_zero,exp_zero,mul_one,Nat.sub_sub] at eq
  rw [eq]
  rw [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  ring

theorem alter_site (hr : 2 ≤ r) (j : ℝ) (x : Bool → ℝ) :
    site (alter (r := r) j) (fun _ => x) = (x false ^ 2 + x true ^ 2)^r +
      j * (2*x false^2*x true^2*(x false^2 + x true^2)^(r-2)) := by
  let a := x false ^ 2
  let b := x true ^ 2
  let p := fun u : Slot r → Bool => localProb u * ∏ i, x (u i)
  let X := fun u : Slot r → Bool => ∑ i, signOf (u i)
  have h (t : ℝ) : (∑ u, p u * exp (t * X u)) =
      (a*exp (2*t)+b*exp (-2*t))^r := by
    let y := fun i => x i * exp (t * signOf i)
    have e : (y false ^ 2 + y true ^ 2) = (a*exp (2*t)+b*exp (-2*t)) := by
      simp [y,signOf,a,b,mul_pow,← exp_nat_mul]
    rw [← e,← local_site r y,site_sum]
    apply sum_congr rfl
    intro u _
    simp only [p,X,y,mul_sum,exp_sum,prod_mul_distrib,mul_assoc]
  have z : (∑ u, p u) = (a+b)^r := by simpa using h 0
  have hz := second p X a b hr h
  rw [site_sum]
  have ne : (r:ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have ne' : (r:ℝ)-1 ≠ 0 := by have : (2:ℝ) ≤ r := by exact_mod_cast hr
                               linarith
  let k := j * r / (2*((r:ℝ)-1))
  calc
    _ = (1+k) * (∑ u, p u) - k / (2*r:ℝ)^2 * (∑ u, p u * X u ^ 2) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      unfold k p X alter mixed bias
      ring
    _ = _ := by
      rw [z,hz]
      change _ = (a+b)^r + j * (2*a*b*(a+b)^(r-2))
      have e : (a+b)^r = (a+b)^(r-2)*(a+b)^2 := by rw [← pow_add,Nat.sub_add_cancel hr]
      have e' : (a+b)^(r-1) = (a+b)^(r-2)*(a+b) := by
        rw [← pow_succ,show r-2+1 = r-1 by omega]
      rw [e,e']
      unfold k
      field_simp
      ring

end PortField
end
