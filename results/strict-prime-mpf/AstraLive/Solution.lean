import AstraLive.Degrees
import AstraLive.Odd
import AstraLive.Twist

namespace StrictMPF

theorem even_fibers {I : Type} (E : I → I → Prop) (H : I × Bool → I × Bool → Prop)
    (symm : ∀ x y, H x y → H y x) (loopless : ∀ x, ¬H x x)
    (two : ∀ x, ∃ y z, y ≠ z ∧ H x y ∧ H x z)
    (same : ∀ x y z, H x y → H x z → y.1 = z.1)
    (commute : ∀ x y, (∃ z, H x z ∧ E z.1 y.1) ↔ (∃ z, E x.1 z.1 ∧ H z y)) :
    HasFlip E := by
  have pick (i : I) : ∃ j : I, H (i, false) (j, false) := by
    rcases two (i, false) with ⟨⟨j, b⟩, ⟨k, c⟩, hne, hj, hk⟩
    have hjk : j = k := same (i, false) (j, b) (k, c) hj hk
    subst k
    cases b with
    | false => exact ⟨j, hj⟩
    | true =>
      cases c with
      | false => exact ⟨j, hk⟩
      | true => exact False.elim (hne rfl)
  let f : I → I := fun i => Classical.choose (pick i)
  have edge (i : I) : H (i, false) (f i, false) :=
    Classical.choose_spec (pick i)
  have back (i : I) : H (f i, false) (i, false) :=
    symm (i, false) (f i, false) (edge i)
  unfold HasFlip
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    exact same (f i, false) (f (f i), false) (i, false)
      (edge (f i)) (back i)
  · intro i hi
    have h := edge i
    rw [hi] at h
    exact loopless (i, false) h
  · intro i j
    have hc := commute (i, false) (f j, false)
    constructor
    · intro hij
      rcases hc.mp ⟨(f i, false), edge i, hij⟩ with ⟨z, he, hz⟩
      have ez : z.1 = j :=
        same (f j, false) z (j, false)
          (symm z (f j, false) hz) (back j)
      change E i z.1 at he
      rw [ez] at he
      exact he
    · intro hij
      rcases hc.mpr ⟨(j, false), hij, edge j⟩ with ⟨z, hz, he⟩
      have ez : z.1 = f i :=
        same (i, false) z (f i, false) hz (edge i)
      change E z.1 (f j) at he
      rw [ez] at he
      exact he

end StrictMPF
