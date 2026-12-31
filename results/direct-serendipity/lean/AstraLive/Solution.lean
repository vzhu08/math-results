import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem DirectCell.greedyBound
    (s : ℕ) (hs : 0 < s) (w : ℕ → ℕ → ℝ) (a : ℕ → ℝ)
    (D C : ℝ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hw : ∀ i j, 0 ≤ w i j ∧ w i j ≤ 1)
    (ha : ∀ j < s, 0 ≤ a j)
    (pick : ∀ k < s, ∀ j < s,
      (∏ i ∈ Finset.range k, w i j) ≤ ∏ i ∈ Finset.range k, w i k)
    (step : ∀ j < s,
      (∏ i ∈ Finset.range j, w i j) * a j ≤
        C * (D + ∑ k ∈ Finset.range j, (∏ i ∈ Finset.range k, w i j) * a k)) :
    D + (∏ i ∈ Finset.range (s - 1), w i (s - 1)) *
      (∑ j ∈ Finset.range s, a j) ≤ D * (1 + C) ^ s := by
  let G (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, w i j
  let H (n : ℕ) : ℝ := D + ∑ k ∈ Finset.range n, G k * a k
  have hstep (j : ℕ) (hj : j < s) : G j * a j ≤ C * H j := by
    refine (step j hj).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine add_le_add le_rfl (Finset.sum_le_sum ?_)
    intro k hk
    have hks : k < s := (Finset.mem_range.mp hk).trans hj
    exact mul_le_mul_of_nonneg_right (pick k hks j hj) (ha k hks)
  have hbound (n : ℕ) : n ≤ s → H n ≤ D * (1 + C) ^ n := by
    induction n with
    | zero => intro _; simp [H]
    | succ n ih =>
      intro hn
      have hns : n < s := hn
      calc
        H (n + 1) = H n + G n * a n := by
          simp only [H, Finset.sum_range_succ, add_assoc]
        _ ≤ H n + C * H n := add_le_add le_rfl (hstep n hns)
        _ = H n * (1 + C) := by rw [mul_add (H n) 1 C, mul_one, mul_comm (H n) C]
        _ ≤ D * (1 + C) ^ n * (1 + C) :=
          mul_le_mul_of_nonneg_right (ih hns.le) (add_nonneg zero_le_one hC)
        _ = D * (1 + C) ^ (n + 1) := by rw [pow_succ, mul_assoc]
  have hprefix (j k n : ℕ) (hkn : k ≤ n) :
      (∏ i ∈ Finset.range n, w i j) ≤ ∏ i ∈ Finset.range k, w i j := by
    induction hkn with
    | refl => exact le_rfl
    | @step n _ ih =>
      rw [Finset.prod_range_succ]
      have hp : 0 ≤ ∏ i ∈ Finset.range n, w i j :=
        Finset.prod_nonneg fun i _ => (hw i j).1
      exact (mul_le_of_le_one_right hp (hw n j).2).trans ih
  rw [Finset.mul_sum]
  refine le_trans ?_ (hbound s le_rfl)
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro j hj
  have hjs : j < s := Finset.mem_range.mp hj
  refine mul_le_mul_of_nonneg_right ?_ (ha j hjs)
  exact (hprefix (s - 1) j (s - 1) (Nat.le_sub_one_of_lt hjs)).trans
    (pick j hjs (s - 1) (Nat.sub_lt hs Nat.one_pos))

theorem DirectCell.correctedLift
    {E B Y : Type} [AddCommGroup E] [AddCommGroup B] [AddCommGroup Y]
    (tr : E →+ B) (ev : E →+ Y) (lift : B →+ E) (bulk : Y →+ E)
    (recover : B → Y → E) (P : E → Prop)
    (ht : ∀ b, tr (lift b) = b)
    (hz : ∀ y, tr (bulk y) = 0) (hb : ∀ y, ev (bulk y) = y)
    (he : ∀ p, P p → recover (tr p) (ev p) = p)
    (hn : ∀ b y, ev (recover b y) = y) :
    let I := fun b y =>
      let q := recover b y
      let v := lift (b - tr q)
      q + v - bulk (ev v)
    (∀ b y, tr (I b y) = b ∧ ev (I b y) = y) ∧
      ∀ p, P p → I (tr p) (ev p) = p := by
  dsimp only
  constructor
  · intro b y
    constructor
    · rw [map_sub, map_add, ht, hz, sub_zero, add_comm, sub_add_cancel]
    · rw [map_sub, map_add, hb, add_sub_cancel_right, hn]
  · intro p hp
    simp [he p hp]

theorem DirectCell.interiorObstruction
    {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (h : m < Module.finrank ℝ Q)
    (M : Q →ₗ[ℝ] E) (L : E →ₗ[ℝ] (Fin m → ℝ)) (bd : E → ℝ)
    (c G K : ℝ) (hk : 0 ≤ K)
    (inside : ∀ q, c * ‖q‖ ≤ ‖M q‖)
    (outside : ∀ q, bd (M q) ≤ G * ‖q‖)
    (stable : ∀ q, L (M q) = 0 → ‖M q‖ ≤ K * bd (M q)) :
    c ≤ K * G := by
  have hni : ¬Function.Injective (L.comp M) := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_fin] at hdim
    exact h.not_ge hdim
  obtain ⟨q, hz, hq⟩ : ∃ q : Q, L (M q) = 0 ∧ q ≠ 0 := by
    by_contra hnone
    apply hni
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    by_contra hn
    exact hnone ⟨q, hq, hn⟩
  have hmul : c * ‖q‖ ≤ K * G * ‖q‖ := by
    calc
      c * ‖q‖ ≤ ‖M q‖ := inside q
      _ ≤ K * bd (M q) := stable q hz
      _ ≤ K * (G * ‖q‖) := mul_le_mul_of_nonneg_left (outside q) hk
      _ = K * G * ‖q‖ := (mul_assoc _ _ _).symm
  exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hq)
