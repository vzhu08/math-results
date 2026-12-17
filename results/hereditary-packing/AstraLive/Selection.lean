import AstraLive.Compact

open Finset Filter Topology
namespace FamilyPacking

lemma select_blocks {F : Set (Finset ℕ)} {B : Set ℕ} {w : ℕ → ℝ}
    (hw : Good F w) (hs : Saturates F B w) : Packing F B := by
  let g (j : ℕ) := (1/2 : ℝ)^j
  have hg (j : ℕ) : 0 < g j := pow_pos (by norm_num) _
  choose pick hmem hloc hmass using fun j N =>
    hs N (1 - g j / 4) (by linarith [hg j])
  let N : ℕ → ℕ := Nat.rec 0 (fun j n => max (j+1) ((pick j n).sup id + 1))
  let E (j : ℕ) := pick j (N j)
  have hn (j : ℕ) : j ≤ N j := by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left _ _
  have hsep (j : ℕ) : (E j).sup id + 1 ≤ N (j+1) := le_max_right _ _
  have hne (j : ℕ) : (E j).Nonempty := by
    by_contra he
    have hh : 1 - g j / 4 < ∑ i ∈ E j, w i := hmass _ _
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hh
    have : g j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · intro j
    refine ⟨hmem _ _, hne j, ?_⟩
    intro i hi
    obtain ⟨hb, hi'⟩ := hloc j (N j) i hi
    exact ⟨hb, (hn j).trans hi'⟩
  · intro j a ha b hb
    have ha' : a ≤ (E j).sup id := Finset.le_sup (f := id) ha
    have hb' := (hloc (j+1) (N (j+1)) b hb).2
    exact lt_of_lt_of_le (Nat.lt_succ_of_le ha') ((hsep j).trans hb')
  · intro k
    refine ⟨w, fun i _ => ⟨hw.1.1 i, hw.1.2 i⟩, fun s h _ => hw.2 s h, ?_⟩
    have hg' : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hu := hg'.sum_le_tsum (range k) (fun j _ => (hg j).le)
    have ht : ∑' j, g j = 2 := by
      unfold g
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [ht] at hu
    unfold cost
    calc
      _ ≤ ∑ j ∈ range k, g j / 4 := by
        refine sum_le_sum fun j _ => ?_
        change 1 - ∑ i ∈ pick j (N j), w i ≤ g j / 4
        linarith [hmass j (N j)]
      _ ≤ 1/2 := by
        rw [← sum_div]
        linarith

theorem packing_iff {F : Set (Finset ℕ)} (hF : Family F) (B : Set ℕ) :
    Packing F B ↔ ∃ w, Good F w ∧ Saturates F B w := by
  constructor
  · rintro ⟨E, hE, h⟩
    obtain ⟨w, hw, hk⟩ := coherence F E (fun j => (hE.1 j).1) (fun k => extend hF (h k))
    have hsum : Summable (fun j => 1 - ∑ i ∈ E j, w i) :=
      summable_of_sum_range_le (fun j => sub_nonneg.mpr (hw.2 _ (hE.1 j).1)) hk
    refine ⟨w, hw, ?_⟩
    intro N r hr
    obtain ⟨j, hj, hN⟩ := ((hsum.tendsto_atTop_zero.eventually
      (gt_mem_nhds (sub_pos.mpr hr))).and (eventually_ge_atTop N)).exists
    refine ⟨E j, (hE.1 j).1, ?_, ?_⟩
    · intro i hi
      obtain ⟨hb, hi'⟩ := (hE.1 j).2.2 i hi
      exact ⟨hb, hN.trans hi'⟩
    · change 1 - ∑ i ∈ E j, w i < 1 - r at hj
      linarith
  · rintro ⟨w, hw, hs⟩
    exact select_blocks hw hs

end FamilyPacking
