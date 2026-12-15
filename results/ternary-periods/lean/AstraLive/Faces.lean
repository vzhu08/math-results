import AstraLive.Periods
import Mathlib.Data.Fintype.Pi

namespace Nussbaum

abbrev Face (n : ℕ) := Fin n → Option Bool
abbrev Vertex (n : ℕ) := Fin n → Bool

variable {G : Type} [AddCommGroup G] {n : ℕ}

def Fits (f : Face n) (x : Vertex n) : Prop :=
  ∀ i b, f i = some b → x i = b

def Meet (f g : Face n) : Prop :=
  ∀ i a b, f i = some a → g i = some b → a = b

def Graph (F : G → Face n) (D : Set G) : Prop :=
  ∀ g h, Meet (F g) (F h) ↔ h - g ∈ D

theorem Meet.self (f : Face n) : Meet f f :=
  fun _ _ _ a b => Option.some.inj (a.symm.trans b)

theorem Meet.symm {f g : Face n} (h : Meet f g) : Meet g f :=
  fun i a b h₁ h₂ => (h i b a h₂ h₁).symm

theorem Fits.meet {f g : Face n} {x : Vertex n} (h : Fits f x) (k : Fits g x) :
    Meet f g := fun i a b ha hb => (h i a ha).symm.trans (k i b hb)

theorem consensus {α : Type} (f : α → Face n) (C : Set α)
    (h : ∀ a ∈ C, ∀ b ∈ C, Meet (f a) (f b)) :
    ∃ y : Vertex n, ∀ a ∈ C, Fits (f a) y := by
  classical
  refine ⟨fun i => decide (∃ a ∈ C, f a i = some true), ?_⟩
  intro a ha i b hb
  cases b
  · apply decide_eq_false
    rintro ⟨u, hu, he⟩
    exact Bool.false_ne_true (h a ha u hu i false true hb he)
  · exact decide_eq_true ⟨a, ha, hb⟩

variable {F : G → Face n} {D : Set G} {g h : G}

theorem Graph.zero (hg : Graph F D) : 0 ∈ D := by
  simpa using (hg 0 0).mp (Meet.self _)

theorem Graph.neg (hg : Graph F D) {d : G} (hd : d ∈ D) : -d ∈ D := by
  have hm := (hg 0 d).mpr (by simpa)
  simpa using (hg d 0).mp hm.symm

theorem Graph.period_sub (hg : Graph F D) : (Period D : Set G) ⊆ D := by
  intro a ha
  simpa using (ha 0).mpr hg.zero

theorem Graph.shift (hg : Graph F D) {g' : G} (hp : g' - g ∈ Period D)
    (hm : Meet (F h) (F g)) : Meet (F h) (F g') := by
  apply (hg h g').mpr
  have e : g' - h = g - h + (g' - g) := by abel
  rw [e]
  exact (hp _).mpr ((hg h g).mp hm)

theorem Graph.twins (hg : Graph F D) (eq : F g = F h) : h - g ∈ Period D := by
  intro d
  have e : d + (h - g) = h - (g - d) := by abel
  rw [e, ← hg, ← eq, hg, sub_sub_cancel]

theorem free_ext {f g : Face n} (hm : Meet f g)
    (h : ∀ i, f i = none ↔ g i = none) : f = g := by
  funext i
  specialize h i
  cases hf : f i <;> cases hg : g i <;> simp_all only [
    reduceCtorEq, iff_false, iff_true, not_true_eq_false, Option.some.injEq]
  exact hm i _ _ hf hg

end Nussbaum
