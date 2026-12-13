module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
namespace Unitary

/-- A lower bound on p+1 gives this budget for p and its later chain. -/
def weight (x : ℚ) : ℚ := x / (x - 2)

def potential (s : List ℚ) : ℚ := (s.map weight).prod

/-- An overestimate of the completions allowed by the odd prime supplies.
An ordinary step spends one supply and leaves a fresh one. A step with
successor a power of two advances the threshold for such successors. -/
inductive Tail : ℚ → List ℚ → ℚ → Prop where
  | done {y : ℚ} {s : List ℚ} (hy : 2 < y) (hs : ∀ x ∈ s, 2 < x) : Tail y s 1
  | spend {y x p f : ℚ} {l r : List ℚ} (hx : 2 < x) (hp : x ≤ p+1)
      (rest : Tail y (2*p :: (l ++ r)) f) :
      Tail y (l ++ x :: r) ((p+1)/p * f)
  | power {y p f : ℚ} {s : List ℚ} (hy : 2 < y) (hp : y ≤ p+1)
      (rest : Tail (2*(p+1)) (2*p :: s) f) :
      Tail y s ((p+1)/p * f)

theorem one_le_weight {x : ℚ} (hx : 2 < x) : 1 ≤ weight x := by
  rw [weight, le_div_iff₀ (by linarith : 0 < x - 2)]
  linarith

theorem weight_anti {x y : ℚ} (hx : 2 < x) (h : x ≤ y) :
    weight y ≤ weight x := by
  rw [weight, weight, div_le_div_iff₀ (by linarith : 0 < y-2) (by linarith : 0 < x-2)]
  linarith

private theorem enough {s : List ℚ} (hs : ∀ x ∈ s, 2 < x) : 1 ≤ potential s := by
  induction s with
  | nil => simp [potential]
  | cons x xs ih =>
    have a := one_le_weight (hs x (by simp))
    have b := ih (fun z hz => hs z (by simp [hz]))
    simpa [potential] using one_le_mul_of_one_le_of_one_le a b

private theorem move {p : ℚ} (hp : 1 < p) :
    (p+1)/p * weight (2*p) = weight (p+1) := by
  have hp₁ : 0 < p := by linarith
  have hp₂ : 0 < 2*p-2 := by linarith
  have hp₃ : 0 < p+1-2 := by linarith
  unfold weight
  field_simp
  ring

/-- The square is needed to pay for all subsequent powers of two. -/
theorem reserve {x : ℚ} (hx : 2 < x) : weight (2*x)^2 ≤ weight x := by
  unfold weight
  have a : 0 < x-2 := by linarith
  have b : 0 < 2*x-2 := by linarith
  have c : 0 < x := by linarith
  rw [div_pow, div_le_div_iff₀ (pow_pos b 2) a]
  nlinarith

theorem Tail.bound {y f : ℚ} {s : List ℚ} (h : Tail y s f) :
    f ≤ weight y ^ 2 * potential s ∧ (∀ x ∈ s, 2 < x) := by
  induction h with
  | done hy hs =>
    exact ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_weight hy)) (enough hs), hs⟩
  | @spend y x p f l r hx hp _ ih =>
    have hp' : 1 < p := by linarith
    have hs : ∀ z ∈ (l ++ r), 2 < z :=
      fun z hz => ih.2 z (List.mem_cons_of_mem _ hz)
    have hpos : 0 ≤ potential (l ++ r) := le_trans (by norm_num) (enough hs)
    constructor
    · calc
        _ ≤ (p+1)/p * (weight y ^ 2 * potential (2*p :: (l ++ r))) :=
          mul_le_mul_of_nonneg_left ih.1 (div_nonneg (by linarith) (by linarith))
        _ = weight y ^ 2 * (weight (p+1) * potential (l ++ r)) := by
          rw [← move hp']
          simp only [potential, List.map_cons, List.prod_cons]
          ring
        _ ≤ weight y ^ 2 * (weight x * potential (l ++ r)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (weight_anti hx hp) hpos) (sq_nonneg _)
        _ = _ := by
          simp only [potential, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          ring
    · simp only [List.mem_append, List.mem_cons] at hs ⊢
      grind
  | @power y p f s hy hp _ ih =>
    have hp' : 1 < p := by linarith
    have hx : 2 < p+1 := by linarith
    have hs : ∀ z ∈ s, 2 < z := fun z hz => ih.2 z (List.mem_cons_of_mem _ hz)
    have hn : 0 ≤ potential s := le_trans (by norm_num) (enough hs)
    have hw : 0 ≤ weight (p+1) := le_trans (by norm_num) (one_le_weight hx)
    refine ⟨?_, hs⟩
    calc
      _ ≤ (p+1)/p * (weight (2*(p+1)) ^ 2 * potential (2*p :: s)) :=
        mul_le_mul_of_nonneg_left ih.1 (div_nonneg (by linarith) (by linarith))
      _ = (weight (2*(p+1)) ^ 2 * weight (p+1)) * potential s := by
        rw [← move hp']
        simp only [potential, List.map_cons, List.prod_cons]
        ring
      _ ≤ weight (p+1)^2 * potential s := by
        rw [pow_two (weight (p+1))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (reserve hx) hw) hn
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw (weight_anti hy hp) _) hn

end Unitary
