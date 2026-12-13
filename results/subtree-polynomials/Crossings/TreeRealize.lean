module

public import Crossings.Twins
public import Crossings.Prescribe

@[expose] public section
noncomputable section
namespace Crossings
open RT Finset
open scoped Polynomial

/-- The two shifted families generate all monomials from degree three on. -/
theorem TwinGap.power (n : ℕ) : TwinGap (fun x => x^(n+3)) := by
  have hz (x : ℝ) :
      factor 1 x - (1+x+x^2+x^3) * factor 0 x = x := by
    simp only [factor, geo]
    ring
  have h := (step_gap 1 n).add
    ((((step_gap 0 n).add (step_gap 0 (n+1))).add (step_gap 0 (n+2))).add
      (step_gap 0 (n+3))).neg
  convert h using 1
  funext x
  calc
    x^(n+3) = x^(n+2) * x := by ring
    _ = x^(n+2) * (factor 1 x - (1+x+x^2+x^3) * factor 0 x) := by rw [hz]
    _ = _ := by ring

/-- A pair of trees of maximum degree at most four and with matching local
subtree counts at the two roots can realize any difference divisible by x³. -/
theorem subtree_realization (P : ℤ[X]) : TwinGap (fun x => x^3 * value P x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [value, Polynomial.eval₂_add, mul_add] using hp.add hq
  | monomial n z =>
    have he : (fun x : ℝ => x^3 * value (Polynomial.monomial n z) x) =
        (fun x : ℝ => (z : ℝ) * x^(n+3)) := by
      funext x
      simp only [value, Polynomial.eval₂_monomial, Int.coe_castRingHom, pow_add]
      ring
    rw [he]
    exact (TwinGap.power n).scale z


def Matched (t u : RT) : Prop :=
  t.size = u.size ∧ Nat.card t.G.edgeSet = Nat.card u.G.edgeSet ∧
  (∀ v, Nat.card (t.G.neighborSet v) ≤ 4) ∧ (∀ w, Nat.card (u.G.neighborSet w) ≤ 4) ∧
  ∀ x, t.R x = u.R x

theorem matched_of_safe {t u : RT} (ht : t.safe 3) (hu : u.safe 3)
    (hs : t.size = u.size) (hr : ∀ x, t.R x = u.R x) : Matched t u := by
  have deg {a : RT} (h : a.safe 3) (v : a.V) : Nat.card (a.G.neighborSet v) ≤ 4 := by
    by_cases hv : v = a.v
    · subst v
      exact le_trans h.1 (by decide)
    · exact h.2 _ hv
  refine ⟨hs, ?_, deg ht, deg hu, hr⟩
  suffices he : Nat.card t.G.edgeSet + 1 = Nat.card u.G.edgeSet + 1 from Nat.add_right_cancel he
  rw [(SimpleGraph.isTree_iff_connected_and_card.mp t.tree).2,
    (SimpleGraph.isTree_iff_connected_and_card.mp u.tree).2,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hs

/-- The exact polynomial realization holds even for degree-four trees. -/
theorem tree_reliability (P : ℤ[X]) :
    ∃ t u : RT, Matched t u ∧ P.natDegree + 4 ≤ t.size ∧
      ∀ p : ℝ, p < 1 → reliability t.G p - reliability u.G p =
        p^3 * (1-p)^(t.size - (P.natDegree+3)) * value P p := by
  obtain ⟨t, u, ht, hu, hn, hs, hr, hd⟩ :=
    (subtree_realization (liftOdds P)).pad (P.natDegree + 4)
  refine ⟨t, u, matched_of_safe ht hu hs hr, hn, fun p hp => ?_⟩
  have hne := (sub_pos.mpr hp).ne'
  unfold size at hn hs ⊢
  unfold U at hd
  rw [reliability_eq _ hp, reliability_eq _ hp, ← hs, ← mul_sub, hd]
  rw [liftOdds_eq P hp, pow_sub₀ _ hne (show P.natDegree + 3 ≤ Fintype.card t.V by omega),
    pow_add, div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  ring

theorem tree_prescribe {k : ℕ} (r : Fin k → ℚ) :
    ∃ t u : RT, Matched t u ∧
      ∀ p : ℝ, 0 < p → p < 1 →
        (reliability t.G p = reliability u.G p ↔ ∃ i, p = (r i : ℝ)) ∧
        (∃ a : ℝ, 0 < a ∧ reliability t.G p - reliability u.G p = a * ∏ i, (p - (r i : ℝ))) := by
  obtain ⟨t, u, hm, _, hd⟩ := tree_reliability (target r)
  refine ⟨t, u, hm, fun p hp hp' => ?_⟩
  let a := p^3 * (1-p)^(t.size - ((target r).natDegree+3)) * ∏ i, ((r i).den : ℝ)
  have ha : 0 < a := by
    have hq := sub_pos.mpr hp'
    have pos (s : Finset (Fin k)) : 0 < ∏ t ∈ s, ((r t).den : ℝ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert t s ht ih =>
        rw [prod_insert ht]
        exact mul_pos (by exact_mod_cast (r t).den_pos) ih
    exact mul_pos (by positivity) (pos univ)
  have eq : reliability t.G p - reliability u.G p = a * ∏ t, (p - (r t : ℝ)) := by
    rw [hd p hp', value_target, ← mul_assoc]
  refine ⟨?_, a, ha, eq⟩
  rw [← sub_eq_zero, eq, mul_eq_zero, or_iff_right ha.ne', prod_eq_zero_iff]
  simp [sub_eq_zero]

end Crossings
