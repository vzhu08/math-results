import AstraLive.Distance

open Finset Filter Topology
namespace FamilyPacking

theorem vanishing {F : Set (Finset ℕ)} (h : Large F) {w : ℕ → ℝ} (hw : Good F w) :
    Tendsto w atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let M := {i | ε ≤ w i}
  have hf : M.Finite := by
    by_contra hi
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    obtain ⟨s, hs, hM, hc⟩ := h M hi k
    have hh : ∑ _i ∈ s, ε ≤ ∑ i ∈ s, w i :=
      sum_le_sum fun i hi' => hM i hi'
    rw [sum_const, hc, nsmul_eq_mul] at hh
    exact (not_lt_of_ge (hh.trans (hw.2 s hs))) ((div_lt_iff₀ he).mp hk)
  obtain ⟨N, hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ w i from hw.1.1 i)]
  exact lt_of_not_ge fun hh => hi.not_ge (hN (show i ∈ M from hh))

lemma spare_family {F : Set (Finset ℕ)} (hF : Family F) : Family (spare F) := by
  refine ⟨fun i => Or.inl (hF.single i), ?_⟩
  intro s t hs ht
  rcases hs with hs|⟨a, ha, he⟩
  · exact Or.inl (hF.lower hs ht)
  by_cases hat : a ∈ t
  · exact Or.inr ⟨a, hat, hF.lower he (erase_subset_erase a ht)⟩
  · exact Or.inl (hF.lower he (fun i hi =>
      mem_erase.mpr ⟨fun h => hat (h ▸ hi), ht hi⟩))

lemma exchange {F : Set (Finset ℕ)} (hF : Family F)
    {s : Finset ℕ} (hs : s ∈ spare F) (hne : s.Nonempty) :
    ∃ i ∈ s, s.erase i ∈ F := by
  rcases hs with hs|h
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, hi, hF.lower hs (erase_subset i s)⟩
  · exact h

lemma spare_obstruction {F : Set (Finset ℕ)} (hF : Family F) (hl : Large F)
    (B : Set ℕ) : ¬ Packing (spare F) B := by
  intro h
  obtain ⟨w, hw, hs⟩ := (packing_iff (spare_family hF) B).mp h
  have old : Good F w := ⟨hw.1, fun s h' => hw.2 s (Or.inl h')⟩
  obtain ⟨s, _, _, hsum⟩ := hs 0 0 zero_lt_one
  obtain ⟨a, ha⟩ : ∃ i, 0 < w i := by
    by_contra! he
    exact hsum.not_ge (sum_nonpos fun i _ => he i)
  have ha' : w a ≤ 1 := hw.1.2 a
  have he := (vanishing hl old).eventually (gt_mem_nhds (half_pos ha))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  obtain ⟨t, ht, hloc, hm⟩ := hs (max N (a+1)) (1 - w a / 2) (by linarith)
  have hne : t.Nonempty := by
    by_contra h'
    rw [not_nonempty_iff_eq_empty.mp h', sum_empty] at hm
    linarith
  have hat : a ∉ t := fun h' =>
    Nat.not_succ_le_self a ((le_max_right _ _).trans (hloc a h').2)
  obtain ⟨i, hi, her⟩ := exchange hF ht hne
  have hi' : w i < w a / 2 := hN i ((le_max_left _ _).trans (hloc i hi).2)
  have hnot : a ∉ t.erase i := fun h' => hat (mem_of_mem_erase h')
  have hin : insert a (t.erase i) ∈ spare F :=
    Or.inr ⟨a, mem_insert_self _ _, by rwa [erase_insert hnot]⟩
  have hbound := hw.2 _ hin
  rw [sum_insert hnot] at hbound
  linarith [sum_erase_add _ w hi]

theorem no_spare (K : Type) [RCLike K] {F : Set (Finset ℕ)} (hF : Family F)
    (hl : Large F) (B : Set ℕ) {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hqp : q ≤ p) :
    ¬ Attains K (spare F) B p q := by
  rw [attainment_iff K (spare_family hF) B hp hq hqp]
  exact spare_obstruction hF hl B

end FamilyPacking
