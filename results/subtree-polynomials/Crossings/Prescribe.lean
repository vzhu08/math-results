module

public import Crossings.Reliability
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph Finset
open scoped Polynomial

variable {k : ℕ}

/-- Each repeated entry specifies another unit of multiplicity. -/
def target (r : Fin k → ℚ) : ℤ[X] :=
  ∏ i, (Polynomial.C ((r i).den : ℤ) * Polynomial.X - Polynomial.C (r i).num)

theorem value_target (r : Fin k → ℚ) (p : ℝ) :
    value (target r) p = (∏ i, ((r i).den : ℝ)) * ∏ i, (p - (r i : ℝ)) := by
  unfold value target
  rw [Polynomial.eval₂_finsetProd, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hd : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Int.coe_castRingHom, Int.cast_natCast, Rat.cast_def]
  field_simp

/-- Prescribe the complete intersection set and the sign on every gap. -/
theorem prescribe (r : Fin k → ℚ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ H.Connected ∧ Fintype.card V = Fintype.card W ∧
      Nat.card G.edgeSet = Nat.card H.edgeSet ∧
      ∀ p : ℝ, 0 < p → p < 1 →
        (reliability G p = reliability H p ↔ ∃ i, p = (r i : ℝ)) ∧
        (∃ a : ℝ, 0 < a ∧ reliability G p - reliability H p = a * ∏ i, (p - (r i : ℝ))) := by
  obtain ⟨V, W, i, j, G, H, gc, hc, _, hcard, he, hd⟩ := realize_reliability (target r)
  refine ⟨V, W, i, j, G, H, gc, hc, hcard, he, fun p hp hp' => ?_⟩
  let a := p^3 * (1-p)^(Fintype.card V - ((target r).natDegree+3)) * ∏ i, ((r i).den : ℝ)
  have ha : 0 < a := by
    have hq := sub_pos.mpr hp'
    have pos (s : Finset (Fin k)) : 0 < ∏ t ∈ s, ((r t).den : ℝ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert t s ht ih =>
        rw [prod_insert ht]
        exact mul_pos (by exact_mod_cast (r t).den_pos) ih
    exact mul_pos (by positivity) (pos univ)
  have eq : reliability G p - reliability H p = a * ∏ t, (p - (r t : ℝ)) := by
    rw [hd p hp', value_target, ← mul_assoc]
  refine ⟨?_, a, ha, eq⟩
  rw [← sub_eq_zero, eq, mul_eq_zero, or_iff_right ha.ne', prod_eq_zero_iff]
  simp [sub_eq_zero]

end Crossings
