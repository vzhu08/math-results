import AstraLive.Compact

open Set Topology Filter

namespace URec

theorem profile_iff (w : ℕ → ℂ) :
    Obstruction w ↔ ∃ z : Path, z 0 = pin ∧ Weighted w z ∧ ¬ Returned z := by
  classical
  constructor
  · rintro ⟨p, B, g, h, ok⟩
    obtain ⟨z, _, good⟩ := compact_profile w p B g h ok
    refine ⟨z, (good 0).1, ?_, ?_⟩
    · intro q
      exact ⟨g q, fun m => (good (max q m)).2.1 q (le_max_left _ _) m (le_max_right _ _)⟩
    · intro ret
      obtain ⟨L, runs⟩ := ret p
      obtain ⟨i, hi⟩ := runs (h L)
      exact (not_lt_of_ge ((good L).2.2 L le_rfl i)) hi
  · rintro ⟨z, init, frequent, bad⟩
    have bounded : ∀ j, ∃ b : ℕ, dist (z j) (0 : V) ≤ b :=
      fun j => (exists_nat_gt (dist (z j) (0 : V))).imp fun _ h => h.le
    choose B bound using bounded
    unfold Weighted Syndetic at frequent
    choose g gaps using frequent
    unfold Returned at bad
    obtain ⟨p, missing⟩ := not_forall.mp bad
    have holes : ∀ L : ℕ, ∃ s : ℕ, ∀ i : Fin (L+1), eps p ≤ dist (z (s+i.val)) pin := by
      intro L
      have miss : ¬ ∀ m : ℕ, ∃ i : Fin (L+1), dist (z (m+i.val)) pin < eps p :=
        fun h => missing ⟨L, h⟩
      obtain ⟨m, hm⟩ := not_forall.mp miss
      exact ⟨m, fun i => le_of_not_gt (fun ht => hm ⟨i, ht⟩)⟩
    choose h avoid using holes
    exact ⟨p, B, g, h, fun _ => ⟨z, fun j _ => bound j, init,
      fun q _ m _ => gaps q m, fun L _ => avoid L⟩⟩

end URec
