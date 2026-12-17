import AstraLive.Scal

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E S : Type} [Fintype V] [Fintype E] [Fintype S]

def D (t : ℝ) := kernel (exp t) 0 (exp (-t))

def B (t : ℝ) := kernel (cosh t) (sinh t) (cosh t)

theorem tilt (F : (Slot r → Bool) → ℝ) (h : ℝ) :
    act F (D (h/(2*r))) = (fun u => F u * exp (h * bias u)) := by
  funext u
  rw [act,sum_eq_single u]
  · have e (i : Slot r) :
        D (h/(2*r)) (u i) (u i) = exp ((h/(2*r))*signOf (u i)) := by
      cases u i <;> simp [D,kernel,signOf]
    simp_rw [e]
    rw [← exp_sum,← mul_sum,bias,Nat.cast_ofNat]
    congr 2
    ring
  · intro c _ hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    have h0 : D (h/(2*r)) (c i) (u i) = 0 := by
      cases h1 : c i <;> cases h2 : u i <;> simp_all [D,kernel]
    rw [prod_eq_zero (mem_univ i) h0,mul_zero]
  simp

theorem scale (u a b c : ℝ) : sandwich (D (u/2)) (kernel a b c) =
    kernel (a*exp u) b (c*exp (-u)) := by
  have e : exp (u/2)*exp (u/2) = exp u := by rw [← exp_add]; congr 1; ring
  have d : exp (-(u/2))*exp (-(u/2)) = exp (-u) := by rw [← exp_add]; congr 1; ring
  have o : exp (u/2)*exp (-(u/2)) = 1 := by rw [← exp_add]; simp
  funext i k
  cases i <;> cases k <;> simp [D,kernel,sandwich] <;>
    first | rw [← e]; ring | rw [← d]; ring |
      exact (show _ from by linear_combination b * o)

theorem basis (u δ : ℝ) : sandwich H (kernel (exp u) δ (exp (-u))) =
    kernel (cosh u + δ) (sinh u) (cosh u - δ) := by
  funext i k
  cases i <;> cases k <;> simp [sandwich,H,kernel,cosh_eq,sinh_eq] <;>
    ring_nf <;> simp [sq_sqrt] <;> ring

theorem boost (f : E × Bool ≃ V × Slot r) (hr : 2 ≤ r) (j h δ : ℝ) :
    Z f (fun u => alter j u * exp (h * bias u)) (kernel 1 δ 1) =
    Z f (dual j) (kernel (cosh (h/r)+δ) (sinh (h/r)) (cosh (h/r)-δ)) := by
  have hh : h/(2*r) = h/r/2 := by ring
  rw [← tilt,hh,push,scale,one_mul,one_mul,← back hr j,push,basis]

theorem Z_sum [DecidableEq (V × S)] (f : E × Bool ≃ V × S)
    (F : (S → Bool) → ℝ) (M : Mat) :
    Z f F M = ∑ c : V × S → Bool, (∏ v, F (fun i => c (v,i))) *
      ∏ j, M (c (f (j,false))) (c (f (j,true))) := by
  unfold Z
  congr 1
  exact congrArg (@Finset.univ (V × S → Bool)) (Subsingleton.elim _ _)

theorem reverse (f : E × Bool ≃ V × Slot r) (j h δ : ℝ) :
    Z f (fun u => alter j u * exp (-h * bias u)) (kernel 1 δ 1) =
      Z f (fun u => alter j u * exp (h * bias u)) (kernel 1 δ 1) := by
  let flip : Equiv.Perm (Port V r → Bool) := Function.Involutive.toPerm (fun u i => !(u i))
    (by intro u; funext i; simp)
  rw [Z_sum,Z_sum]
  refine Fintype.sum_equiv flip _ _ ?_
  intro u
  congr 1
  · apply prod_congr rfl
    intro v _
    let x := fun i => u (v,i)
    change alter j x * exp (-h * bias x) =
      alter j (fun i => !(x i)) * exp (h * bias (fun i => !(x i)))
    rw [(alter_flip j x).1,(alter_flip j x).2,mul_neg,neg_mul]
  apply prod_congr rfl
  intro k _
  change kernel 1 δ 1 _ _ = kernel 1 δ 1 (!(u (f (k,false)))) (!(u (f (k,true))))
  cases u (f (k,false)) <;> cases u (f (k,true)) <;> rfl

end PortField
end
