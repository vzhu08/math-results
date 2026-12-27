import AstraLive.Restriction
import AstraLive.Forest
import AstraLive.Law

open Finset
open scoped Classical
noncomputable section
namespace RwgMst
variable {n K : ℕ}

private theorem weight_block (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (A : Finset (Fin n)) (ha : A.Nonempty) (g : Sample A.card K → ℝ) :
    (∑ w : Sample n K, if A ∈ blocks (seen w t) then mass p w * g (induce w A) else 0) =
    tail p K t ^ (A.card * (n - A.card)) *
      ∑ u : Sample A.card K, if spans (seen u t) then mass p u * g u else 0 := by
  have h := weight_closed p hK t ht A (fun u => if spans (seen u t) then g u else 0)
  simp only [mul_ite, mul_zero] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro w _
  simp only [block_induce w t A ha, ite_and]

/-- Sum the contribution of components in any fixed family of nonempty vertex sets. -/
private theorem family_sum (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (g : (i : ℕ) → Sample i K → ℝ) (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, A.Nonempty) :
    (∑ w : Sample n K, ∑ A ∈ F,
      if A ∈ blocks (seen w t) then mass p w * g A.card (induce w A) else 0) =
    ∑ j ∈ Icc 1 n, (((F.filter fun A => A.card = j).card : ℝ) *
      tail p K t ^ (j * (n - j))) *
      (∑ u : Sample j K, if spans (seen u t) then mass p u * g j u else 0) := by
  let f := fun j => tail p K t ^ (j * (n - j)) *
    (∑ u : Sample j K, if spans (seen u t) then mass p u * g j u else 0)
  have hcard : ∀ A ∈ F, A.card ∈ Icc 1 n := by
    intro A ha
    exact mem_Icc.mpr ⟨card_pos.mpr (hF A ha), by simpa using card_le_univ A⟩
  rw [sum_comm]
  calc
    _ = ∑ A ∈ F, f A.card := sum_congr rfl fun A ha =>
      weight_block p hK t ht A (hF A ha) (g A.card)
    _ = ∑ j ∈ Icc 1 n, ∑ _A ∈ F.filter (fun A => A.card = j), f j :=
      (sum_fiberwise_of_maps_to' (g := Finset.card) hcard f).symm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [sum_const, nsmul_eq_mul, mul_assoc]

private theorem card_root (v : Fin n) (j : ℕ) (hj : 1 ≤ j) :
    ((univ.filter (fun A : Finset (Fin n) => v ∈ A)).filter
      (fun A => A.card = j)).card = Nat.choose (n-1) (j-1) := by
  let F := univ.filter (fun A : Finset (Fin n) => v ∈ A)
  suffices (F.filter (fun A => A.card = j)).card =
      ((univ.erase v).powersetCard (j - 1)).card by
    simpa [F, card_powersetCard, card_erase_of_mem] using this
  refine card_bij (fun A _ => A.erase v) ?_ ?_ ?_
  · intro A ha
    obtain ⟨hf, hcard⟩ := mem_filter.mp ha
    have hv := (mem_filter.mp hf).2
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _, notMem_erase _ _⟩,
      by rw [card_erase_of_mem hv, hcard]⟩
  · intro A ha B hb h
    have hva := (mem_filter.mp (mem_filter.mp ha).1).2
    have hvb := (mem_filter.mp (mem_filter.mp hb).1).2
    exact (insert_erase hva).symm.trans ((congrArg (insert v) h).trans (insert_erase hvb))
  · intro B hb
    obtain ⟨hs, hcard⟩ := mem_powersetCard.mp hb
    have hv := (subset_erase.mp hs).2
    refine ⟨insert v B, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩, ?_⟩,
      erase_insert hv⟩
    rw [card_insert_of_notMem hv, hcard, Nat.sub_add_cancel hj]

theorem block_sum (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (g : (i : ℕ) → Sample i K → ℝ) (n : ℕ) :
    (∑ w : Sample n K, mass p w * ∑ A ∈ blocks (seen w t), g A.card (induce w A)) =
    ∑ j ∈ Icc 1 n, ((Nat.choose n j : ℝ) * tail p K t ^ (j * (n - j))) *
      (∑ u : Sample j K, if spans (seen u t) then mass p u * g j u else 0) := by
  let F := univ.filter (fun A : Finset (Fin n) => A.Nonempty)
  refine Eq.trans ?_ ((family_sum p hK t ht g F (fun _ ha => (mem_filter.mp ha).2)).trans ?_)
  · apply sum_congr rfl
    intro w _
    have hs : blocks (seen w t) ⊆ F := by
      intro A ha
      exact mem_filter.mpr ⟨mem_univ _, (mem_blocks.mp ha).1⟩
    rw [mul_sum, sum_ite_mem, inter_eq_right.mpr hs]
  · apply sum_congr rfl
    intro j hj
    have he : F.filter (fun A => A.card = j) = (univ : Finset (Fin n)).powersetCard j := by
      ext A
      rw [mem_filter, mem_powersetCard]
      refine ⟨fun h => ⟨subset_univ _, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, card_pos.mp (h.2.symm ▸ (mem_Icc.mp hj).1)⟩
    rw [he, card_powersetCard, card_univ, Fintype.card_fin]

theorem root_sum (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ Icc 1 n, ((Nat.choose (n-1) (j-1) : ℝ) * tail p K t ^ (j * (n - j))) *
      (∑ u : Sample j K, if spans (seen u t) then mass p u else 0)) = 1 := by
  let v : Fin n := ⟨0, hn⟩
  let F := univ.filter (fun A : Finset (Fin n) => v ∈ A)
  have hf : ∀ A ∈ F, A.Nonempty := fun _ ha => ⟨v, (mem_filter.mp ha).2⟩
  have h := family_sum p hK t ht (fun _ _ => 1) F hf
  simp only [mul_one] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply sum_congr rfl
    intro j hj
    unfold F
    rw [card_root v j (mem_Icc.mp hj).1]
  · refine Eq.trans ?_ (mass_total (n := n) p hK)
    apply sum_congr rfl
    intro w _
    obtain ⟨A, ⟨ha, hv⟩, hu⟩ := unique_block (seen w t) v
    rw [sum_eq_single_of_mem A (mem_filter.mpr ⟨mem_univ _, hv⟩), ite_eq_left ha]
    intro B hb hne
    exact ite_eq_right (fun hB => hne (hu B ⟨hB, (mem_filter.mp hb).2⟩))

end RwgMst
