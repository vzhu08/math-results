import AstraLive.Defs

namespace StrictMPF

private theorem three (g : Fin 3 → Fin 3) (inv : Function.Involutive g) :
    ∃ a, g a = a := by
  by_contra bad
  have ne : ∀ a, g a ≠ a := fun a h => bad ⟨a, h⟩
  have n0 := ne 0
  have n1 := ne 1
  have n2 := ne 2
  have pair : ∀ a b, g a = b → g b = a := by
    intro a b e
    rw [← e, inv a]
  have p01 := pair 0 1
  have p02 := pair 0 2
  have p12 := pair 1 2
  have p21 := pair 2 1
  have p10 := pair 1 0
  have p20 := pair 2 0
  omega

theorem odd_fibers {I : Type} (E : I → I → Prop)
    (A : I × Fin 3 → I × Fin 3 → Prop) (m : I × Fin 3 → I × Fin 3)
    (quotient : ∀ i j, E i j ↔ ∃ a b, A (i, a) (j, b))
    (inv : Function.Involutive m) (free : ∀ x, m x ≠ x)
    (preserves : ∀ x y, A x y → A (m x) (m y))
    (fibers : ∀ i a, (m (i, a)).1 = (m (i, 0)).1) : HasFlip E := by
  let f := fun i => (m (i, 0)).1
  let g := fun i a => (m (i, a)).2
  have repr : ∀ i a, m (i, a) = (f i, g i a) :=
    fun i a => Prod.ext (fibers i a) rfl
  have twice : ∀ i a, (f (f i), g (f i) (g i a)) = (i, a) := by
    intro i a
    rw [← repr, ← repr, inv (i, a)]
  have invol : Function.Involutive f := fun i => congrArg Prod.fst (twice i 0)
  have free' : ∀ i, f i ≠ i := by
    intro i hi
    have gi : Function.Involutive (g i) := by
      intro a
      have eq : g (f i) (g i a) = a := congrArg Prod.snd (twice i a)
      rwa [hi] at eq
    obtain ⟨a, ha⟩ := three (g i) gi
    exact free (i, a) (by rw [repr, hi, ha])
  have forward : ∀ i j, E i j → E (f i) (f j) := by
    intro i j edge
    obtain ⟨a, b, e⟩ := (quotient i j).mp edge
    have e' := preserves _ _ e
    rw [repr, repr] at e'
    exact (quotient _ _).mpr ⟨_, _, e'⟩
  refine ⟨f, invol, free', fun i j => ⟨?_, forward i j⟩⟩
  intro hij
  have edge := forward _ _ hij
  rwa [invol i, invol j] at edge

end StrictMPF
