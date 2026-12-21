import AstraLive.Variance
import AstraLive.Marking

open Finset
namespace ReadK
variable {J A I : Type} [Fintype J] [DecidableEq J] [Fintype A] [Fintype I]

/-- Each nonempty set has a label to charge, and the sum of all charges to
any one label is bounded by its marginal squared. -/
private theorem label_squares [DecidableEq I] (a : Finset I → ℝ) (b : I → ℝ)
    (ha : ∀ S, 0 ≤ a S)
    (hb : ∀ i, (∑ S ∈ (univ : Finset I).powerset with i ∈ S, a S) ≤ b i) :
    (∑ S ∈ (univ : Finset I).powerset.erase ∅, (a S)^2) ≤ ∑ i, (b i)^2 := by
  let cost (S : Finset I) (i : I) := if i ∈ S then (a S)^2 else 0
  have hn (S : Finset I) (i : I) : 0 ≤ cost S i := by
    unfold cost
    split
    · exact sq_nonneg _
    · exact le_rfl
  calc
    _ ≤ ∑ S ∈ (univ : Finset I).powerset.erase ∅, ∑ i, cost S i := by
      apply sum_le_sum
      intro S hS
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
      have h : cost S i ≤ ∑ j, cost S j :=
        single_le_sum (fun j _ => hn S j) (mem_univ i)
      simpa only [cost,hi,ite_true] using h
    _ ≤ ∑ S ∈ (univ : Finset I).powerset, ∑ i, cost S i :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun S _ _ => sum_nonneg fun i _ => hn S i)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      unfold cost
      rw [← sum_filter]
      have hi : 0 ≤ b i := (sum_nonneg fun S _ => ha S).trans (hb i)
      rw [sq (b i)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb i) hi)
      rw [sum_mul]
      apply sum_le_sum
      intro S hS
      have h : a S ≤ b i := (single_le_sum (fun T _ => ha T) hS).trans (hb i)
      rw [sq]
      exact mul_le_mul_of_nonneg_left h (ha S)

private theorem projected_energy [DecidableEq I] (μ : Law J A) (U : Finset J)
    (w : Finset I → (J → A) → ℝ) (f : I → (J → A) → ℝ)
    (hw : ∀ S x, 0 ≤ w S x)
    (hm : ∀ i x, (∑ S ∈ (univ : Finset I).powerset with i ∈ S, w S x) ≤ f i x) :
    (∑ S ∈ (univ : Finset I).powerset.erase ∅, μ.var (μ.proj U (w S))) ≤
      ∑ i, μ.energy (μ.proj U (f i)) := by
  calc
    _ ≤ ∑ S ∈ (univ : Finset I).powerset.erase ∅, μ.energy (μ.proj U (w S)) :=
      sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)
    _ ≤ _ := by
      simp only [Law.energy,Law.avg]
      rw [sum_comm,sum_comm (s := (univ : Finset I))]
      apply sum_le_sum
      intro x _
      rw [← mul_sum,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Steps.weight_nn μ x)
      refine label_squares (fun S => μ.proj U (w S) x) (fun i => μ.proj U (f i) x) ?_ ?_
      · intro S
        exact sum_nonneg fun y _ => mul_nonneg (Steps.weight_nn μ y) (hw S _)
      · intro i
        rw [← Steps.proj_sum μ U _ w x]
        exact sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hm i _) (Steps.weight_nn μ y)

theorem projected_pgf (μ : Law J A) (B : I → Finset J) (k : ℕ)
    (hk : ∀ j, (users B j).card ≤ k) (f : I → (J → A) → ℝ)
    (hf : ∀ i, Local (B i) (f i)) (hi : ∀ i x, f i x = 0 ∨ f i x = 1)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (U : Finset J) :
    μ.var (μ.proj U (pgf f z)) ≤ (2:ℝ)^k * ∑ i, μ.energy (μ.proj U (f i)) := by
  classical
  obtain ⟨w,h0,hw,hm,hloc⟩ := marks B f hf hi z hz hz'
  let D := (univ : Finset I).powerset.erase ∅
  rw [← h0]
  refine le_trans (Steps.telescope μ U (w ∅) D w (2^k) ?_) ?_
  · intro T j _ x
    let d (S : Finset I) := μ.proj (insert j T) (w S) x - μ.proj T (w S) x
    let K := (users B j).powerset
    have vanish : ∑ S ∈ K, d S = 0 := by
      unfold d K
      rw [sum_sub_distrib,← Steps.proj_sum μ _ _ w x,← Steps.proj_sum μ T _ w x,
        Steps.ignore μ (hloc j) (notMem_erase _ _) T,sub_self]
    have h0K : ∅ ∈ K := mem_powerset.mpr (empty_subset _)
    have he : d ∅ = -(∑ S ∈ K.erase ∅, d S) :=
      eq_neg_of_add_eq_zero_left ((add_sum_erase K d h0K).trans vanish)
    have sub : K.erase ∅ ⊆ D := by
      intro S hS
      exact mem_erase.mpr ⟨(mem_erase.mp hS).1,mem_powerset.mpr (subset_univ _)⟩
    have hc : (K.erase ∅).card ≤ 2^k := by
      refine (card_le_card (erase_subset _ _)).trans ?_
      rw [show K = (users B j).powerset from rfl,card_powerset]
      exact Nat.pow_le_pow_right (by decide) (hk j)
    change (d ∅)^2 ≤ _
    rw [he,neg_sq]
    exact Steps.cs sub hc d
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (projected_energy μ U w f hw hm)
      (pow_nonneg (by norm_num) _)

end ReadK
