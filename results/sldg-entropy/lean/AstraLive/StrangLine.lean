import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Projected translations of affine data on two periodic unit cells. -/
noncomputable section
namespace StrangDG

def Line (f : ℝ → ℝ) : Prop := ∃ a b : ℝ, ∀ x, f x = a + b * x

theorem Line.interp {f} (h : Line f) (x : ℝ) :
    f x = f 0 + (f 1 - f 0) * x := by
  obtain ⟨a,b,e⟩ := h
  rw [e x, e 0, e 1]
  ring

theorem Line.reflect {f} (h : Line f) : Line (fun x => f (1-x)) := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a+b, -b, fun x => by dsimp; rw [e]; ring⟩

theorem Line.integral {f} (h : Line f) : (∫ x in (0 : ℝ)..1, f x) = f (1/2) := by
  obtain ⟨a,b,e⟩ := h
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp only [smul_eq_mul]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

private theorem moment (a b l r : ℝ) (k : ℕ) :
    (∫ x in l..r, x ^ k * (a + b * x)) =
    a * ((r ^ (k + 1) - l ^ (k + 1)) / (k + 1)) +
    b * ((r ^ (k + 2) - l ^ (k + 2)) / (k + 2)) := by
  have e : (fun x : ℝ => x ^ k * (a + b * x)) =
      fun x => a * x ^ k + b * x ^ (k + 1) := by funext x; ring
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · push_cast
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

-- Moment differences divided by distance, extended polynomially to zero.
-- The rows (4,-6) and (-6,12) invert the Gram matrix of 1,x.
def response (s : ℝ) (p f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let b := f 1 - f 0
  let J := p 1 - f 0
  let D := p 1 - p 0 - b
  let m := -b + J - D*s/2
  let n := -b/2 + J*s/2 - D*s^2/6
  (4*m - 6*n) + (12*n - 6*m)*x

theorem response_zero (p f : ℝ → ℝ) (x : ℝ) :
    response 0 p f x = -(f 1 - f 0) + (p 1 - f 0)*(4-6*x) := by
  dsimp [response]
  ring

private theorem right_moments {p f w : ℝ → ℝ} (hp : Line p) (hf : Line f)
    (s : ℝ) (hw : ∀ x, w x = f x + s * response s p f x) (k : ℕ) (hk : k ≤ 1) :
    (∫ x in (0 : ℝ)..1, x^k * w x) =
      (∫ x in (0 : ℝ)..s, x^k * p (1+x-s)) + (∫ x in s..1, x^k * f (x-s)) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,g⟩ := hp
  have e (x) : w x = (a+s * response s p f 0) +
      (b+s*(response s p f 1 - response s p f 0))*x := by
    rw [hw, h x]; dsimp [response]; ring
  have e' (x) : p (1+x-s) = (c+d*(1-s)) + d*x := by rw [g]; ring
  have e'' (x) : f (x-s) = (a-b*s) + b*x := by rw [h]; ring
  simp_rw [e, e', e'', moment]
  interval_cases k <;> norm_num [response, h, g] <;> ring

def Remap (s : ℝ) (u w : Bool → ℝ → ℝ) : Prop :=
  let r := fun x : ℝ => if s < 0 then 1 - x else x
  |s| < 1 ∧ ∀ i : Bool, ∀ k : ℕ, k ≤ 1 →
    (∫ x in (0 : ℝ)..1, x ^ k * w i (r x)) =
      (∫ x in (0 : ℝ)..|s|, x ^ k * u (!i) (r (1 + x - |s|))) +
      (∫ x in |s|..1, x ^ k * u i (r (x - |s|)))

-- Splitting the speed at zero keeps this expression continuous even when
-- the field changes sign. The actual increment is t times this function.
def change (t v : ℝ) (p f : ℝ → ℝ) (x : ℝ) : ℝ :=
  max v 0 * response (t*v) p f x +
  max (-v) 0 * response (-(t*v)) (fun z => p (1-z)) (fun z => f (1-z)) (1-x)

theorem Line.add {f g} (hf : Line f) (hg : Line g) : Line (fun x => f x + g x) := by
  obtain ⟨a,b,e⟩ := hf
  obtain ⟨c,d,r⟩ := hg
  exact ⟨a+c,b+d,fun x => by dsimp; rw [e,r]; ring⟩

theorem Line.scale {f} (hf : Line f) (k : ℝ) : Line (fun x => k * f x) := by
  obtain ⟨a,b,e⟩ := hf
  exact ⟨k*a,k*b,fun x => by dsimp; rw [e]; ring⟩

theorem change_line (t v : ℝ) (p f : ℝ → ℝ) : Line (change t v p f) := by
  have h (s : ℝ) (g u : ℝ → ℝ) : Line (response s g u) := ⟨_, _, fun x => rfl⟩
  exact ((h (t*v) p f).scale _).add (((h (-(t*v)) (fun z => p (1-z))
    (fun z => f (1-z))).reflect).scale _)

theorem change_cont {v : ℝ → ℝ} {p f : ℝ → ℝ → ℝ} {x : ℝ}
    (hv : ContinuousAt v 0) (hp : ∀ z, ContinuousAt (fun t => p t z) 0)
    (hf : ∀ z, ContinuousAt (fun t => f t z) 0) :
    ContinuousAt (fun t => change t (v t) (p t) (f t) x) 0 := by
  unfold change response
  dsimp only
  fun_prop

theorem remap_change {t v : ℝ} {u w : Bool → ℝ → ℝ} (ht : 0 < t)
    (hs : |t*v| < 1) (hu : ∀ i, Line (u i))
    (hw : ∀ i x, w i x = u i x + t * change t v (u (!i)) (u i) x) :
    Remap (t*v) u w := by
  refine ⟨hs, fun i k hk => ?_⟩
  by_cases hv : v < 0
  · have hn := mul_neg_of_pos_of_neg ht hv
    simp only [hn, ite_true, abs_of_neg hn]
    apply right_moments (w := fun x => w i (1-x))
      (hu (!i)).reflect (hu i).reflect (-(t*v)) _ k hk
    intro x
    simp only [hw, change, max_eq_right hv.le, max_eq_left (neg_nonneg.mpr hv.le),
      zero_mul, zero_add, sub_sub_cancel]
    ring
  · have hv' := le_of_not_gt hv
    have hn := mul_nonneg ht.le hv'
    simp only [not_lt.mpr hn, ite_false, abs_of_nonneg hn]
    apply right_moments (hu (!i)) (hu i) (t*v) _ k hk
    intro x
    simp only [hw, change, max_eq_left hv', max_eq_right (neg_nonpos.mpr hv'),
      zero_mul, add_zero]
    ring

end StrangDG
