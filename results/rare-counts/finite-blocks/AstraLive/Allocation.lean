import AstraLive.Variance

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]


namespace ChargeAux

variable (μ : Law J A)

theorem energy_nn (f : (J → A) → ℝ) : 0 ≤ μ.energy f :=
  sum_nonneg fun x _ => mul_nonneg (Steps.weight_nn μ x) (sq_nonneg _)

theorem contract (U : Finset J) (f : (J → A) → ℝ) :
    μ.energy (μ.proj U f) ≤ μ.energy f := by
  have h := ProductAux.energy_diff μ U univ (subset_univ _) f
  rw [Steps.proj_full] at h
  exact sub_nonneg.mp (h.symm ▸ energy_nn μ _)

/-- Projecting an increment onto an arbitrary set of observed inputs
can only decrease the energy of that increment. -/
theorem observed (U T T' : Finset J) (h : T ⊆ T') (f : (J → A) → ℝ) :
    μ.var (μ.proj (U ∩ T') f) - μ.var (μ.proj (U ∩ T) f) ≤
      μ.energy (μ.proj T' f) - μ.energy (μ.proj T f) := by
  have hs : U ∩ T ⊆ U ∩ T' := inter_subset_inter (Subset.refl _) h
  have hp : μ.proj U (fun x => μ.proj T' f x - μ.proj T f x) =
      (fun x => μ.proj (U ∩ T') f x - μ.proj (U ∩ T) f x) := by
    rw [← ProductAux.tower μ U T', ← ProductAux.tower μ U T]
    funext x
    simp only [Law.proj, Law.avg, mul_sub, sum_sub_distrib]
  simp only [Law.var, Steps.mean_proj, sub_sub_sub_cancel_right]
  rw [ProductAux.energy_diff μ _ _ h, ProductAux.energy_diff μ _ _ hs, ← hp]
  exact contract μ U _

theorem prefix_bound (B : I → Finset J) (k : ℕ) (hk : ∀ j, (users B j).card ≤ k)
    (T : Finset J) :
    ∃ give : I → ((J → A) → ℝ) → ℝ, ∀ f,
      (∀ i, 0 ≤ give i f ∧ give i f ≤ μ.energy (μ.proj T f)) ∧
      (∑ i, give i f) ≤ k * μ.energy (μ.proj T f) ∧
      ∀ S : Finset I, μ.var (μ.proj (S.biUnion B ∩ T) f) ≤ ∑ i ∈ S, give i f := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, ?_⟩
    intro f
    refine ⟨fun _ => ⟨le_rfl, energy_nn μ _⟩, ?_, ?_⟩
    · rw [sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (energy_nn μ _)
    · intro S
      simp only [inter_empty, Law.var, Steps.proj_empty, Law.energy,
        ProductAux.const, sub_self, sum_const_zero, le_refl]
  | @insert j T _ ih =>
    obtain ⟨give, hg⟩ := ih
    let inc (f : (J → A) → ℝ) :=
      μ.energy (μ.proj (insert j T) f) - μ.energy (μ.proj T f)
    let pay (i : I) (f : (J → A) → ℝ) := if j ∈ B i then inc f else 0
    refine ⟨fun i f => give i f + pay i f, ?_⟩
    intro f
    obtain ⟨hi, htotal, hobs⟩ := hg f
    have hinc : 0 ≤ inc f := by
      unfold inc
      rw [ProductAux.energy_diff μ T _ (subset_insert j T)]
      exact energy_nn μ _
    have hp (i : I) : 0 ≤ pay i f ∧ pay i f ≤ inc f := by
      unfold pay
      split <;> simp [hinc]
    have he : μ.energy (μ.proj T f) + inc f = μ.energy (μ.proj (insert j T) f) := by
      unfold inc
      exact add_sub_cancel _ _
    refine ⟨fun i => ⟨add_nonneg (hi i).1 (hp i).1,
      (add_le_add (hi i).2 (hp i).2).trans_eq he⟩, ?_, ?_⟩
    · have hsum : (∑ i, pay i f) = (users B j).card * inc f := by
        unfold pay users
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [sum_add_distrib, hsum, ← he, mul_add]
      exact add_le_add htotal (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk j)) hinc)
    · intro S
      rw [sum_add_distrib]
      by_cases hj : j ∈ S.biUnion B
      · obtain ⟨i, hiS, hji⟩ := mem_biUnion.mp hj
        have hpay : inc f ≤ ∑ i ∈ S, pay i f := by
          have hi : pay i f = inc f := ite_eq_left hji
          exact hi.symm.le.trans (single_le_sum (f := fun i => pay i f)
            (fun a _ => (hp a).1) hiS)
        have hh := observed μ (S.biUnion B) _ _ (subset_insert j T) f
        exact (sub_le_iff_le_add'.mp hh).trans (add_le_add (hobs S) hpay)
      · have heq : S.biUnion B ∩ insert j T = S.biUnion B ∩ T := by
          ext a
          by_cases ha : a = j
          · subst a
            simp [hj]
          · simp [ha]
        rw [heq]
        exact le_add_of_le_of_nonneg (hobs S) (sum_nonneg fun i _ => (hp i).1)

end ChargeAux

theorem allocation (μ : Law J A) (B : I → Finset J) (k : ℕ)
    (hk : ∀ j, (users B j).card ≤ k) :
    ∃ give : I → ((J → A) → ℝ) → ℝ, ∀ f,
      (∀ i, 0 ≤ give i f ∧ give i f ≤ μ.energy f) ∧
      (∑ i, give i f) ≤ k * μ.energy f ∧
      ∀ S : Finset I, μ.var (μ.proj (S.biUnion B) f) ≤ ∑ i ∈ S, give i f := by
  simpa only [Steps.proj_full, inter_univ] using ChargeAux.prefix_bound μ B k hk univ

end ReadK
