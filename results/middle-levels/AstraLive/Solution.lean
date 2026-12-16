import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace MiddleBlocks

open Equiv.Perm

/-- One downward transposition for each positive-rank orbit of R,
with a single rank-zero orbit, makes R after S a single cycle. -/
theorem join {A : Type} [Finite A] (R S : Equiv.Perm A) (h : A → ℕ)
    (constant : ∀ x, h (R x) = h x)
    (root : ∀ x y, h x = 0 → h y = 0 → R.SameCycle x y)
    (inv : Function.Involutive S)
    (strict : ∀ x, h (S x) = h x → S x = x)
    (parent : ∀ x, 0 < h x → ∃! y, R.SameCycle x y ∧ h (S y) < h y) :
    ∀ x y, (R * S).SameCycle x y := by
  classical
  letI := Fintype.ofFinite A
  have selfCycle (T : Equiv.Perm A) (a : A) : T.SameCycle a a :=
    ⟨0, by rw [zpow_zero, one_apply]⟩
  have step (T : Equiv.Perm A) (a : A) : T.SameCycle a (T a) :=
    ⟨1, by rw [zpow_one]⟩
  have link (a : A) : (R * S).SameCycle (S a) (R a) := by
    simpa only [mul_apply, inv a] using step (R * S) (S a)
  -- A walk from a can restart whenever the next point is a itself.
  have walk (a b : A) (hab : R.SameCycle a b)
      (ok : ∀ z, R.SameCycle a z → h z = h a → R z ≠ a →
        (R * S).SameCycle z (S z)) :
      h b = h a ∧ (R * S).SameCycle a b := by
    obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
    have aux (k : ℕ) :
        R.SameCycle a ((R ^ k) a) ∧ h ((R ^ k) a) = h a ∧
          (R * S).SameCycle a ((R ^ k) a) := by
      induction k with
      | zero =>
        rw [pow_zero, one_apply]
        exact ⟨selfCycle R a, rfl, selfCycle (R * S) a⟩
      | succ k ih =>
        rw [pow_succ', mul_apply]
        refine ⟨ih.1.trans (step R _), (constant _).trans ih.2.1, ?_⟩
        by_cases he : R ((R ^ k) a) = a
        · simpa only [he] using selfCycle (R * S) a
        · exact ih.2.2.trans ((ok _ ih.1 ih.2.1 he).trans (link _))
    rw [← hn]
    exact (aux n).2
  have swapOK (x : A) : (R * S).SameCycle x (S x) := by
    by_contra hx
    let bad (z : A) : Prop := ¬ (R * S).SameCycle z (S z)
    -- Choose a bad endpoint of greatest height.
    have peak (s : Finset A) : ∃ u, bad u ∧ ∀ z ∈ s, bad z → h z ≤ h u := by
      induction s using Finset.induction_on with
      | empty => exact ⟨x, hx, by simp⟩
      | @insert a s _ ih =>
        obtain ⟨u, hu, upper⟩ := ih
        by_cases ha : bad a ∧ h u < h a
        · refine ⟨a, ha.1, ?_⟩
          intro z hz hb
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · exact le_rfl
          · exact (upper z hzs hb).trans (le_of_lt ha.2)
        · refine ⟨u, hu, ?_⟩
          intro z hz hb
          rcases Finset.mem_insert.mp hz with rfl | hzs
          · exact le_of_not_gt (fun hlt => ha ⟨hb, hlt⟩)
          · exact upper z hzs hb
    obtain ⟨u, hu, upper⟩ := peak Finset.univ
    -- Every bad endpoint at this height must point downward.
    have down (z : A) (hz : bad z) (he : h z = h u) : h (S z) < h z := by
      have hbadS : bad (S z) := by
        intro hc
        rw [inv z] at hc
        exact hz hc.symm
      have hle : h (S z) ≤ h z :=
        (upper (S z) (Finset.mem_univ _) hbadS).trans he.ge
      refine lt_of_le_of_ne hle ?_
      intro heq
      exact hz (by simpa only [strict z heq] using selfCycle (R * S) z)
    have du := down u hu rfl
    obtain ⟨v, _, unique⟩ := parent u (lt_of_le_of_lt (Nat.zero_le _) du)
    have huv : u = v := unique u ⟨selfCycle R u, du⟩
    -- Uniqueness lets us walk all the way from R u back to u.
    have back : (R * S).SameCycle (R u) u := by
      refine (walk (R u) u (step R u).symm ?_).2
      intro z hz he hne
      by_contra hbad
      have dz := down z hbad (he.trans (constant u))
      have hzv : z = v := unique z ⟨(step R u).trans hz, dz⟩
      exact hne (congrArg R (hzv.trans huv.symm))
    exact hu (back.symm.trans (link u).symm)
  have follow (x y : A) (hxy : R.SameCycle x y) :
      h y = h x ∧ (R * S).SameCycle x y :=
    walk x y hxy (fun z _ _ _ => swapOK z)
  -- Descend through the parent swaps until reaching rank zero.
  have descend (n : ℕ) (x : A) (hx : h x ≤ n) :
      ∃ r, h r = 0 ∧ (R * S).SameCycle x r := by
    induction n generalizing x with
    | zero =>
      exact ⟨x, Nat.eq_zero_of_le_zero hx, selfCycle (R * S) x⟩
    | succ n ih =>
      by_cases hzero : h x = 0
      · exact ⟨x, hzero, selfCycle (R * S) x⟩
      obtain ⟨y, ⟨hxy, dy⟩, _⟩ := parent x (Nat.pos_of_ne_zero hzero)
      obtain ⟨hy, path⟩ := follow x y hxy
      have bound : h (S y) ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le dy (hy.le.trans hx))
      obtain ⟨r, hr, hsr⟩ := ih (S y) bound
      exact ⟨r, hr, path.trans ((swapOK y).trans hsr)⟩
  intro x y
  obtain ⟨r, hr, hxr⟩ := descend (h x) x le_rfl
  obtain ⟨s, hs, hys⟩ := descend (h y) y le_rfl
  exact hxr.trans ((follow r s (root r s hr hs)).2.trans hys.symm)

end MiddleBlocks
