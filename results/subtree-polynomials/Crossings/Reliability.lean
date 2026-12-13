module

public import Crossings.Realize
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph Finset
open scoped Polynomial
variable {V : Type} [Fintype V]

/-- Probability of a nonempty connected induced survivor set under independent
vertex survival with parameter p. -/
def reliability (G : SimpleGraph V) (p : ℝ) : ℝ := by
  classical
  exact ∑ s ∈ (univ : Finset V).powerset,
    if (G.induce (s : Set V)).Connected then p^s.card * (1-p)^(Fintype.card V - s.card) else 0

theorem reliability_eq (G : SimpleGraph V) {p : ℝ} (hp : p < 1) :
    reliability G p = (1-p)^Fintype.card V * C G (p/(1-p)) := by
  classical
  have hn := (sub_pos.mpr hp).ne'
  unfold reliability C mass
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold term
  split
  · rw [pow_sub₀ _ hn (card_le_univ s), div_pow, div_eq_mul_inv]
    ring
  · rw [mul_zero]

/-- Clear denominators after the inverse change of coordinates p = x/(1+x). -/
def liftOdds (P : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ range (P.natDegree+1), Polynomial.C (P.coeff i) * Polynomial.X^i *
    (1 + Polynomial.X)^(P.natDegree-i)

theorem liftOdds_eq (P : ℤ[X]) {p : ℝ} (hp : p < 1) :
    value (liftOdds P) (p/(1-p)) = value P p / (1-p)^P.natDegree := by
  have hn := (sub_pos.mpr hp).ne'
  have he : 1 + p/(1-p) = (1-p)⁻¹ := by field_simp; ring
  unfold value liftOdds
  rw [Polynomial.eval₂_finsetSum, Polynomial.eval₂_eq_sum_range _ p]
  conv_rhs => rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_add, Polynomial.eval₂_one, he, inv_pow, div_pow]
  rw [pow_sub₀ _ hn hi']
  field_simp

/-- Any integer polynomial can be realized on the open probability interval,
up to a factor whose only zeros are the two endpoints. -/
theorem realize_reliability (P : ℤ[X]) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ H.Connected ∧ P.natDegree + 4 ≤ Fintype.card V ∧
      Fintype.card V = Fintype.card W ∧ Nat.card G.edgeSet = Nat.card H.edgeSet ∧
      ∀ p : ℝ, p < 1 → reliability G p - reliability H p =
        p^3 * (1-p)^(Fintype.card V - (P.natDegree+3)) * value P p := by
  obtain ⟨V, W, i, j, G, H, gc, hc, hn, hcard, he, hd⟩ :=
    (realize (liftOdds P)).connect (P.natDegree + 4)
  refine ⟨V, W, i, j, G, H, gc, hc, hn, hcard, he, fun p hp => ?_⟩
  have hne := (sub_pos.mpr hp).ne'
  rw [reliability_eq _ hp, reliability_eq _ hp, ← hcard, ← mul_sub, hd]
  rw [liftOdds_eq P hp, pow_sub₀ _ hne (show P.natDegree + 3 ≤ Fintype.card V by omega),
    pow_add, div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

end Crossings
