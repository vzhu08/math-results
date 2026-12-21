import AstraLive.Coins
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite Bernoulli averages and the weight of a family of absent witnesses. -/
namespace RangeTest

variable {E I : Type*} [DecidableEq E] {U : Finset E} {p : E → ℝ} {q : ℝ}

omit [DecidableEq E] in
theorem prob_nn (hp : 0 ≤ p) (x : Finset E) : 0 ≤ prob p x :=
  Finset.prod_nonneg fun a _ => hp a

theorem law_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (U x : Finset E) : 0 ≤ law U p x :=
  mul_nonneg (prob_nn hp x) (prob_nn (p := 1 - p) (fun a => sub_nonneg.mpr (hp' a)) _)

theorem avg_mono (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Finset E → ℝ}
    (h : ∀ x, f x ≤ g x) : avg U p f ≤ avg U p g := by
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (law_nn hp hp' U x)

theorem avg_nn (hp : 0 ≤ p) (hp' : p ≤ 1) {f : Finset E → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ avg U p f := by
  simpa [avg] using avg_mono (U := U) (f := fun _ => 0) hp hp' h

theorem avg_sub (U : Finset E) (p : E → ℝ) (f g : Finset E → ℝ) :
    avg U p (fun x => f x - g x) = avg U p f - avg U p g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (U : Finset E) (p : E → ℝ) (c : ℝ) (f : Finset E → ℝ) :
    avg U p (fun x => c * f x) = c * avg U p f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_sum (U : Finset E) (p : E → ℝ) (s : Finset I) (f : I → Finset E → ℝ) :
    avg U p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg U p (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem hit_nn (A x : Finset E) : 0 ≤ hit A x := by
  unfold hit
  split <;> simp

theorem hit_union (A B x : Finset E) : hit (A ∪ B) x = hit A x * hit B x := by
  simp only [hit, Finset.union_subset_iff]
  split_ifs <;> simp_all

theorem avg_hit_mul {A : Finset E} (hA : A ⊆ U) (p : E → ℝ) (f : Finset E → ℝ) :
    avg U p (fun x => hit A x * f x) = prob p A * avg U p (fun x => f (x ∪ A)) := by
  simpa [hit, ite_mul] using force hA p f

theorem avg_hit {A : Finset E} (hA : A ⊆ U) (p : E → ℝ) :
    avg U p (hit A) = prob p A := by
  simpa [avg_one] using avg_hit_mul hA p (fun _ => 1)

theorem avg_hit_le (hp : 0 ≤ p) (hp' : p ≤ 1) {A : Finset E} (hA : A ⊆ U)
    {f : Finset E → ℝ} (hf : Antitone f) :
    avg U p (fun x => hit A x * f x) ≤ prob p A * avg U p f := by
  rw [avg_hit_mul hA]
  exact mul_le_mul_of_nonneg_left (avg_mono hp hp' fun _ => hf Finset.subset_union_left)
    (prob_nn hp _)

noncomputable def avoid (q : ℝ) (B : I → Finset E) (s : Finset I) (x : Finset E) : ℝ :=
  ∏ i ∈ s, (1 - q * hit (B i) x)

variable (B : I → Finset E)

theorem factor_nn (hq : q ≤ 1) (A x : Finset E) : 0 ≤ 1 - q * hit A x := by
  unfold hit
  split <;> simp [sub_nonneg, hq]

theorem avoid_nn (hq : q ≤ 1) (s : Finset I) (x : Finset E) : 0 ≤ avoid q B s x :=
  Finset.prod_nonneg fun i _ => factor_nn hq (B i) x

theorem avoid_anti (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset I) :
    Antitone (avoid q B s) := by
  classical
  intro x y h
  induction s using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i s hi ih =>
    unfold avoid at *
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hm : hit (B i) x ≤ hit (B i) y := by
      by_cases hx : B i ⊆ x
      · simp [hit, hx, Finset.Subset.trans hx h]
      · simpa [hit, hx] using hit_nn (B i) y
    exact mul_le_mul (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hq) _) ih
      (avoid_nn B hq' s y) (factor_nn hq' _ _)

theorem avoid_le_one (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset I) (x : Finset E) :
    avoid q B s x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i s hi ih =>
    unfold avoid
    rw [Finset.prod_insert hi]
    exact (mul_le_of_le_one_left (avoid_nn B hq' s x)
      (sub_le_self _ (mul_nonneg hq (hit_nn _ _)))).trans ih

theorem avoid_lb (hq : 0 ≤ q) (hq' : q ≤ 1) (s : Finset I) (x : Finset E) :
    1 - q * ∑ i ∈ s, hit (B i) x ≤ avoid q B s x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [avoid]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : avoid q B (insert i s) x = (1 - q * hit (B i) x) * avoid q B s x :=
      Finset.prod_insert hi
    rw [h]
    nlinarith [mul_le_of_le_one_right (mul_nonneg hq (hit_nn (B i) x))
      (avoid_le_one B hq hq' s x)]

end RangeTest
