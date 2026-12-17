import AstraLive.Mgf

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

private theorem diff_one {I : Type} (s : Finset I) (x : I → ℝ) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, (1+t*x i)) (∑ i ∈ s, x i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      have h : HasDerivAt (fun t : ℝ => 1 + t * x a) (x a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).fun_mul
          (hasDerivAt_const (0 : ℝ) (x a))).const_add (1 : ℝ)
      simpa [add_comm] using h.fun_mul ih

private theorem ins (f : E × Bool ≃ V × Slot r) (M : Mat)
    (g : (Slot r → Bool) → ℝ) :
    HasDerivAt (fun t => Z f (fun x => localProb x * (1+t*g x)) M)
      ((Fintype.card V:ℝ) * ∑ u, mass f M u * avg g u) 0 := by
  let F := fun (u : Port V r → Bool) (t : ℝ) =>
    mass f M u * ∏ v, (1+t*g (fun i => u (v,i)))
  have h (t) : Z f (fun x => localProb x * (1+t*g x)) M = ∑ u, F u t := by
    rw [Z_sum]
    apply sum_congr rfl
    intro u _
    unfold F mass
    rw [prod_mul_distrib,mul_right_comm]
  simp_rw [h]
  rw [mul_sum]
  apply HasDerivAt.fun_sum (A := F)
  intro u _
  rw [mul_left_comm,avg_mul]
  exact (diff_one univ (fun v => g (fun i => u (v,i)))).const_mul _

theorem insertion (f : E × Bool ≃ V × Slot r) (hr : 2 ≤ r)
    (hn : 0 < Fintype.card V) (s : ℝ) :
    (∑ u, mass f (D s) u * avg mixed u) + (∑ u, mass f (B s) u * avg mixed u) =
      Z f localProb (D s) / 2 := by
  let g := fun u : Slot r → Bool => 1/2 - mixed u
  have e : (fun j => Z f (alter j) (B s)) = fun j => Z f (dual j) (D s) := by
    funext j
    rw [← turn hr j,push,show sandwich H (D s) = B s by simpa [D,B] using basis s 0]
  have h : HasDerivAt (fun j => Z f (alter j) (B s))
      ((Fintype.card V:ℝ) * ∑ u, mass f (B s) u * avg mixed u) 0 := ins f _ _
  rw [e] at h
  have hv : (Fintype.card V:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have eq := mul_left_cancel₀ hv (h.unique (ins f (D s) g))
  rw [eq,← sum_add_distrib,Z_sum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro u _
  have eg : avg g u = 1/2 - avg mixed u := by
    simp only [g,avg,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hv]
  rw [eg]
  unfold mass
  ring



end PortField
end
