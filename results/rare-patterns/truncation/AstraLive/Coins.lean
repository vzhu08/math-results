import AstraLive.Trials
import Mathlib.Tactic.Ring

namespace RangeTest

variable {E : Type*} [DecidableEq E]

theorem avg_insert {a : E} {U : Finset E} (ha : a ∉ U) (p : E → ℝ) (f : Finset E → ℝ) :
    avg (insert a U) p f = (1-p a) * avg U p f + p a * avg U p (fun x => f (insert a x)) := by
  have hx : ∀ x ∈ U.powerset, a ∉ x :=
    fun x h hax => ha (Finset.mem_powerset.mp h hax)
  have hd : Disjoint U.powerset (U.powerset.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro x h h'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h'
    exact hx _ h (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert a) (↑U.powerset : Set (Finset E)) := by
    intro x h y h' he
    simpa only [Finset.erase_insert (hx x h), Finset.erase_insert (hx y h')] using
      congrArg (fun z : Finset E => z.erase a) he
  unfold avg law prob
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj,
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro x h
    have he : insert a U \ x = insert a (U \ x) := by
      ext b
      by_cases hb : b = a <;> simp [hb, hx x h]
    rw [he, Finset.prod_insert (show a ∉ U \ x from
      fun h' => ha (Finset.mem_sdiff.mp h').1), Pi.sub_apply, Pi.one_apply]
    ring
  · apply Finset.sum_congr rfl
    intro x h
    have he : insert a U \ insert a x = U \ x := by
      ext b
      by_cases hb : b = a <;> simp [hb, ha]
    rw [he, Finset.prod_insert (hx x h)]
    ring

theorem avg_one (U : Finset E) (p : E → ℝ) : avg U p (fun _ => 1) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [avg, law, prob]
  | @insert a U ha ih => rw [avg_insert ha, ih]; ring

theorem force {U A : Finset E} (h : A ⊆ U) (p : E → ℝ) (f : Finset E → ℝ) :
    avg U p (fun x => if A ⊆ x then f x else 0) =
    prob p A * avg U p (fun x => f (x ∪ A)) := by
  induction A using Finset.induction_on generalizing U f with
  | empty => simp [prob]
  | @insert a A ha ih =>
    have hau : a ∈ U := h (Finset.mem_insert_self _ _)
    have hsub : A ⊆ U.erase a :=
      Finset.subset_erase.mpr ⟨fun _ hx => h (Finset.mem_insert_of_mem hx), ha⟩
    have hz : avg (U.erase a) p (fun x => if insert a A ⊆ x then f x else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hh : ¬ insert a A ⊆ x := fun hi => (Finset.notMem_erase a U)
        ((Finset.mem_powerset.mp hx) (hi (Finset.mem_insert_self _ _)))
      simp [hh]
    have iff : ∀ x : Finset E, insert a A ⊆ insert a x ↔ A ⊆ x := by
      intro x
      refine ⟨fun hi e he => ?_, fun hi => Finset.insert_subset_insert a hi⟩
      exact (Finset.mem_insert.mp (hi (Finset.mem_insert_of_mem he))).resolve_left
        (by rintro rfl; exact ha he)
    have u : ∀ x : Finset E, insert a x ∪ insert a A = insert a x ∪ A := by
      intro x; ext; simp
    have v : ∀ x : Finset E, x ∪ insert a A = insert a x ∪ A := by
      intro x; ext; simp
    rw [← Finset.insert_erase hau, avg_insert (Finset.notMem_erase a U),
      avg_insert (Finset.notMem_erase a U), hz]
    rw [show prob p (insert a A) = p a * prob p A from Finset.prod_insert ha]
    simp only [iff, u, v]
    rw [ih hsub (fun x => f (insert a x))]
    simp only [Finset.insert_union]
    ring

end RangeTest
