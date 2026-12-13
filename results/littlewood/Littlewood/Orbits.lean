import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite extension has many independent choices of signs on its nonsquares.
The orbit count here works for any finite set of points. -/
noncomputable section
open FiniteField
open scoped Classical

namespace Littlewood
variable (K E : Type*) [Field K] [Field E] [Fintype K] [Fintype E] [Algebra K E]

def conjugates (x : E) : Finset E :=
  Finset.univ.image fun σ : Gal(E/K) => σ x

omit [Fintype K] in
lemma conjugates_invariant (τ : Gal(E/K)) (x : E) :
    conjugates K E (τ x) = conjugates K E x := by
  ext y
  simp only [conjugates, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨τ.trans σ, rfl⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨τ.symm.trans σ, by simp⟩

omit [Fintype K] in
lemma many_orbits (s : Finset E) :
    s.card ≤ Module.finrank K E * (s.image (conjugates K E)).card := by
  apply s.card_le_mul_card_image
  intro b hb
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hb
  have sub : s.filter (fun z => conjugates K E z = conjugates K E u) ⊆ conjugates K E u := by
    intro z hz
    rw [← (Finset.mem_filter.mp hz).2]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  apply (Finset.card_le_card sub).trans
  unfold conjugates
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]

lemma large_field (q n : ℕ) (hq : 3 ≤ q) : 2*n*n + 1 ≤ q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h : n ≤ n*n := Nat.le_mul_self n
    exact le_trans (by nlinarith : 2*(n+1)*(n+1)+1 ≤ (2*n*n+1)*3)
      (Nat.mul_le_mul ih hq)

lemma many_choices (d : ℕ) (hq : 3 ≤ Fintype.card K)
    (he : Module.finrank K E = d+1) (s : Finset E) (hs : 2*s.card = Fintype.card E - 1) :
    d ≤ (s.image (conjugates K E)).card := by
  have h := many_orbits K E s
  rw [he] at h
  have hc : Fintype.card E = Fintype.card K ^ (d+1) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := E), he]
  have hl := large_field _ (d+1) hq
  rw [← hc] at hl
  by_contra! hlt
  have ha := Nat.mul_le_mul_left (d+1) hlt.le
  have hx : 2*((d+1)*(d+1)) ≤ 2*s.card := by rw [hs, ← mul_assoc]; omega
  nlinarith

omit [Fintype K] in
lemma signs (d : ℕ) (s : Finset E) (hc : d ≤ (s.image (conjugates K E)).card)
    (hne : (1 : E) ≠ -1) :
    ∃ encode : (Fin d → Bool) → E → Eˣ,
      (∀ a (τ : Gal(E/K)) (z : E), τ (encode a z) = (encode a (τ z) : E)) ∧
      (∀ a b, (∀ z ∈ s, encode a z = encode b z) → a = b) := by
  let I := s.image (conjugates K E)
  have hi : Fintype.card (Fin d) ≤ Fintype.card ↥I := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact hc
  let e : Fin d ↪ ↥I := (Function.Embedding.nonempty_of_card_le hi).some
  let f (a : Fin d → Bool) (z : E) : Eˣ :=
    if ∃ i, (e i).val = conjugates K E z ∧ a i = true then 1 else -1
  refine ⟨f, ?_, ?_⟩
  · intro a τ z
    simp only [f, conjugates_invariant]
    split <;> simp
  · intro a b hab
    funext i
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (e i).property
    have hh (c : Fin d → Bool) : (∃ j, (e j).val = conjugates K E z ∧ c j = true) ↔
        c i = true := by
      rw [he]
      simp
    have h := hab z hz
    simp only [f, hh] at h
    have hne' : (1 : Eˣ) ≠ -1 := fun hr => hne (congrArg Units.val hr)
    cases ha : a i <;> cases hb : b i <;> simp [ha, hb, hne', Ne.symm hne'] at h ⊢

end Littlewood
