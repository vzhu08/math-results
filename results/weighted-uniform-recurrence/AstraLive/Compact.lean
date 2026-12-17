import AstraLive.Defs

namespace URec

open Filter

private theorem profile_eval_continuous (n : ℕ) :
    Continuous (fun z : Path => z n) :=
  continuous_apply n

private theorem profile_window_closed (w : ℕ → ℂ) (q m k : ℕ) :
    IsClosed {z : Path | ∃ i : Fin (k + 1), hit w z q (m + i.val)} := by
  rw [Set.ofPred_exists]
  refine isClosed_iUnion_of_finite fun i => ?_
  unfold hit
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  have hs : Continuous (scale (w (m + i.val))) := by
    unfold scale mul
    fun_prop
  exact isClosed_le
    ((hs.comp (profile_eval_continuous (m + i.val + j.val))).dist
      (profile_eval_continuous j.val)) continuous_const

theorem compact_profile (w : ℕ → ℂ) (p : ℕ) (B g h : ℕ → ℕ)
    (ok : ∀ N, ∃ z ∈ box B, level w p g h N z) :
    ∃ z ∈ box B, ∀ N, level w p g h N z := by
  let u : ℕ → Path := fun N => Classical.choose (ok N)
  have hu (N : ℕ) : u N ∈ box B ∧ level w p g h N (u N) :=
    Classical.choose_spec (ok N)
  have hbox : IsCompact (box B) := by
    unfold box
    exact isCompact_univ_pi fun j => isCompact_closedBall (0 : V) (B j : ℝ)
  have hub : ∀ N, u N ∈ box B := fun N => (hu N).1
  obtain ⟨z, hz, φ, hφ, ht⟩ := hbox.tendsto_subseq hub
  refine ⟨z, hz, fun N => ?_⟩
  have hev : ∀ᶠ k in atTop, N ≤ φ k :=
    (eventually_ge_atTop N).mono fun k hk => le_trans hk (hφ.id_le k)
  refine ⟨?_, ?_, ?_⟩
  · have hc : IsClosed {y : Path | y 0 = pin} :=
      isClosed_eq (profile_eval_continuous 0) continuous_const
    exact hc.mem_of_tendsto ht
      (Eventually.of_forall fun k => (hu (φ k)).2.1)
  · intro q hq m hm
    exact (profile_window_closed w q m (g q)).mem_of_tendsto ht
      (hev.mono fun k hk =>
        (hu (φ k)).2.2.1 q (le_trans hq hk) m (le_trans hm hk))
  · intro L hL i
    have hc : IsClosed {y : Path | eps p ≤ dist (y (h L + i.val)) pin} :=
      isClosed_le continuous_const
        ((profile_eval_continuous (h L + i.val)).dist continuous_const)
    exact hc.mem_of_tendsto ht
      (hev.mono fun k hk => (hu (φ k)).2.2.2 L (le_trans hL hk) i)

end URec
