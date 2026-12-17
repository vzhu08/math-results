import AstraLive.Mgf

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter


theorem edge_Z (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r)
    (he : ∀ k b, e.mate (f (k,b)) = f (k,!b)) (t : ℝ) :
    Z f localProb (D t) = exp (Fintype.card E * t) * Q e (2*t) := by
  have compat (u : Port V r → Bool) : EdgeColor e u ↔
      ∀ k, u (f (k,false)) = u (f (k,true)) := by
    constructor
    · intro h k
      simpa only [he,Bool.not_true] using h (f (k,true))
    intro h i
    obtain ⟨⟨k,b⟩,rfl⟩ := f.surjective i
    rw [he]
    cases b
    · exact (h k).symm
    exact h k
  rw [Z_sum,edge_expansion,← sum_subtype (univ.filter (EdgeColor e)) (by simp)
    (fun u => penalty (2*t) u * ∏ v, localProb (fun i => u (v,i))),mul_sum,
    sum_filter]
  apply sum_congr rfl
  intro u _
  split
  next h =>
    have hu := (compat u).mp h
    have dp (k) : D t (u (f (k,false))) (u (f (k,true))) =
        exp (t * signOf (u (f (k,false)))) := by
      rw [← hu]
      cases u (f (k,false)) <;> simp [D,kernel,signOf]
    simp_rw [dp]
    let c (i : Port V r) := if u i then (1:ℝ) else 0
    have ht : (∑ k, signOf (u (f (k,false)))) =
        (Fintype.card E:ℝ) - 2 * ∑ v, (∑ i, c (v,i)) / 2 := by
      have port : (∑ v, ∑ i, c (v,i)) = ∑ k, (c (f (k,true)) + c (f (k,false))) := by
        rw [← Fintype.sum_prod_type,← Equiv.sum_comp f c,Fintype.sum_prod_type]
        simp
      simp_rw [mul_sum,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
      rw [port,show (Fintype.card E:ℝ) = ∑ _k : E, (1:ℝ) by simp,← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      unfold c
      rw [← hu]
      cases u (f (k,false)) <;> norm_num [signOf]
    rw [← exp_sum,← mul_sum,ht,penalty,← mul_assoc (exp _) (exp _) _,← exp_add,mul_comm]
    congr 2
    unfold c
    ring
  next h =>
    rw [compat] at h
    push Not at h
    obtain ⟨k,hk⟩ := h
    have h0 : D t (u (f (k,false))) (u (f (k,true))) = 0 := by
      cases a : u (f (k,false)) <;> cases b : u (f (k,true)) <;>
        simp [D,kernel,a,b] at hk ⊢
    rw [prod_eq_zero (mem_univ k) h0,mul_zero]

theorem mgf_D (f : E × Bool ≃ Port V r) (s : ℝ) :
    (∑ u, mass f (D 0) u * exp (s * avg bias u)) =
      Z f localProb (D (s / (r*Fintype.card V))) := by
  rw [massSum,← tilt,push]
  let t := s / (r*Fintype.card V)
  have e : s / Fintype.card V / (2*r) = t/2 := by unfold t; ring
  rw [e,show D 0 = kernel 1 0 1 by simp [D],scale]
  simp [D,t]

theorem mgf_B (f : E × Bool ≃ Port V r) (u s : ℝ) :
    let t := s / (r*Fintype.card V)
    (∑ v, mass f (B u) v * exp (s * avg bias v)) =
      Z f localProb (kernel (cosh u * exp t) (sinh u) (cosh u * exp (-t))) := by
  intro t
  rw [massSum,← tilt,push]
  have e : s / Fintype.card V / (2*r) = t/2 := by unfold t; ring
  rw [e,B,scale]


end PortField
end
