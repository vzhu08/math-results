import AstraLive.Mix
import AstraLive.Act
import AstraLive.Diag
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

def H := kernel (√((2:ℕ):ℝ) / ((2:ℕ):ℝ)) (√((2:ℕ):ℝ) / ((2:ℕ):ℝ)) (-(√((2:ℕ):ℝ) / ((2:ℕ):ℝ)))

def dual (j : ℝ) (u : Slot r → Bool) := localProb u * (1 + j * (1/((2:ℕ):ℝ) - mixed u))

theorem diagonal (F : (Slot r → Bool) → ℝ) (A : Mat) (x : Bool → ℝ) :
    site (act F A) (fun _ => x) = site F (fun _ a => A a false*x false+A a true*x true) := by
  rw [site_act]
  simp [add_comm]

theorem orthogonal (r : ℕ) (A : Mat)
    (ha : ∀ x y, (A false false*x + A false true*y)^2 +
      (A true false*x + A true true*y)^2 = x^2+y^2) :
    act (localProb (r := r)) A = localProb := by
  apply separate _ _ (sym_act _ _ local_sym) local_sym
  intro t
  rw [diagonal,local_site,local_site,ha]

theorem dual_sym (j : ℝ) (σ : Equiv.Perm (Slot r)) (u : Slot r → Bool) :
    dual j (u ∘ σ) = dual j u := by
  unfold dual mixed bias
  rw [local_sym]
  simp only [Function.comp_apply,Equiv.sum_comp σ (fun i => signOf (u i))]

theorem dual_site (hr : 2 ≤ r) (j : ℝ) (x : Bool → ℝ) :
    site (dual (r := r) j) (fun _ => x) =
    (x false^2+x true^2)^(r-2) *
      ((x false^2+x true^2)^2 + j/2*(x false^2-x true^2)^2) := by
  have eq : site (dual (r := r) j) (fun _ => x) =
      (2+j/2)*site (localProb (r := r)) (fun _ => x) - site (alter (r := r) j) (fun _ => x) := by
    unfold site
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold dual alter
    ring
  rw [eq,local_site,alter_site hr]
  have e : (x false^2+x true^2)^r = (x false^2+x true^2)^(r-2)*(x false^2+x true^2)^2 := by
    rw [← pow_add,Nat.sub_add_cancel hr]
  rw [e]
  ring

theorem H_quad (x y : ℝ) :
    (H false false*x + H false true*y)^2 + (H true false*x + H true true*y)^2 = x^2+y^2 ∧
    (H false false*x + H false true*y)^2 - (H true false*x + H true true*y)^2 = 2*x*y := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by linarith)
  simp [H, kernel]
  constructor
  · calc
      _ = (Real.sqrt 2) ^ 2 * (x ^ 2 + y ^ 2) / 2 := by ring
      _ = _ := by
        rw [hs]
        ring
  · calc
      _ = (Real.sqrt 2) ^ 2 * x * y := by ring
      _ = _ := by rw [hs]

private theorem swap_form (x y : ℝ) :
    2*(H false false*x + H false true*y)^2*(H true false*x + H true true*y)^2 =
      1/2*(x^2-y^2)^2 := by
  obtain ⟨h,g⟩ := H_quad x y
  have w := congrArg (fun t : ℝ => t^2) h
  have z := congrArg (fun t : ℝ => t^2) g
  linarith only [w,z]

theorem turn (hr : 2 ≤ r) (j : ℝ) : act (alter (r := r) j) H = dual j := by
  apply separate _ _ (sym_act _ _ (alter_sym j)) (dual_sym j)
  intro t
  rw [diagonal,alter_site hr,dual_site hr,(H_quad _ _).1,swap_form]
  have e (s : ℝ) : s^r = s^(r-2)*s^2 := by rw [← pow_add,Nat.sub_add_cancel hr]
  rw [e]
  ring

theorem back (hr : 2 ≤ r) (j : ℝ) : act (dual (r := r) j) H = alter j := by
  apply separate _ _ (sym_act _ _ (dual_sym j)) (alter_sym j)
  intro t
  rw [diagonal,dual_site hr,alter_site hr,(H_quad _ _).1,(H_quad _ _).2]
  have e (s : ℝ) : s^r = s^(r-2)*s^2 := by rw [← pow_add,Nat.sub_add_cancel hr]
  rw [e]
  ring

end PortField
end
