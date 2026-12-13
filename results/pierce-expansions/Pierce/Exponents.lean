module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/- Exponent arithmetic for the window argument. -/
@[expose] public section
namespace Pierce

noncomputable section

def β : ℝ := (421 - Real.sqrt 85) / 1406
def X (t z : ℝ) := 3 - 10*t - 2*z
def H (t z : ℝ) := 1 - 3*t - z
def Y (t z : ℝ) := 6 - 20*t - 5*z

theorem beta_eq : 703*β^2 - 421*β + 63 = 0 := by
  unfold β
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 85 by norm_num)
  linarith only [hs]

theorem beta_bounds : 2928737 / 10000000 < β ∧ β < 2928738 / 10000000 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 85 by norm_num)
  have h := Real.sqrt_nonneg 85
  have ub : Real.sqrt 85 < 921956 / 100000 := by
    by_contra! h'
    nlinarith
  have lb : 92195 / 10000 < Real.sqrt 85 := by
    by_contra! h'
    nlinarith
  unfold β
  constructor <;> linarith

/-- In the large-window-location case the inherited size condition is
strict, as are the three inherited exponent bounds. -/
theorem outer {t z : ℝ} (ht : β ≤ t) (hz : 1/100 ≤ z) :
    2*X t z - H t z < 0 ∧
    5*X t z < t ∧
    4*X t z + H t z/2 < t ∧
    5*X t z + max (H t z) (max (H t 0) (Y t z))/17 < t := by
  have h := beta_bounds.1
  unfold X H Y
  have hm : max (1-3*t-z) (max (1-3*t-0) (6-20*t-5*z)) <
      17*(t-5*(3-10*t-2*z)) := by
    simp only [max_lt_iff]
    constructor
    · linarith
    constructor <;> linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem inner {t z : ℝ} (ht : β ≤ t) (hz : z ≤ 1/100) :
    7*t - 2 > 0 ∧ 1/2 - 2*t + 6*z < 0 ∧ 3/2 - 6*t + 5*z < 0 := by
  have h := beta_bounds.1
  exact ⟨by linarith, by linarith, by linarith⟩

theorem exceptional {t z : ℝ} (hz : 0 ≤ z)
    (h : t ≤ 3*X t z + H t z/2) : t ≤ 19/65 := by
  unfold X H at h
  linarith

theorem unoptimized {t z : ℝ} (hz : 0 ≤ z)
    (h : t ≤ 4*X t z + max (H t z) (max (H t 0) (Y t z))/17) :
    t ≤ 70/239 := by
  unfold X H Y at h
  rw [max_def, max_def] at h
  split at h <;> split at h
  all_goals linarith

/-- Optimal limiting real choices of the two power parameters. -/
def M := Y β 0
def N := H β 0
def D := 10*N+7*M

theorem balancing : 0 < M ∧ 0 < N ∧ 0 < D ∧
    M * H β 0 = N * Y β 0 ∧
    D * β = D * (4*X β 0) + M * H β 0 := by
  have ub := beta_bounds.2
  unfold D N M H Y X
  refine ⟨by linarith, by linarith, by linarith, by ring, ?_⟩
  linarith only [beta_eq]

theorem optimized {t z : ℝ} (hz : 0 ≤ z)
    (h : t ≤ 4*X t z + max (M * H t 0) (N * Y t z)/D) :
    t ≤ β := by
  obtain ⟨hm,hn,hd,he,hid⟩ := balancing
  by_contra! hlt
  have hx : X t z < X β 0 := by unfold X; linarith
  have hs : H t 0 < H β 0 := by unfold H; linarith
  have hy : Y t z < Y β 0 := by unfold Y; linarith
  have hb : max (M * H t 0) (N * Y t z) < M * H β 0 :=
    max_lt (mul_lt_mul_of_pos_left hs hm) (he.symm ▸ mul_lt_mul_of_pos_left hy hn)
  have hf : max (M * H t 0) (N * Y t z) / D < β - 4*X β 0 := by
    rw [div_lt_iff₀ hd]
    linarith only [hb,hid]
  linarith only [hx,h,hf,hlt]

/-- Bounds for the exponent bookkeeping in the projected-direction supplement. -/
def err (t z : ℝ) := -1 + 3*t + 12*z
def tube (t z : ℝ) := (-1 + 3*t + 19*z)/2

theorem direction_margins {t z : ℝ} (ht : 19/65 ≤ t) (ht' : t ≤ 3/10)
    (hz : z ≤ 3/1000) :
    -1 + 3*t + 14*z < 0 ∧ err t z + X t z < 0 ∧
    2*err t z + 13*X t z/6 < 0 ∧ tube t z < 0 := by
  unfold err X tube
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem direction_outer {t z : ℝ} (ht : 19/65 ≤ t) :
    (1/100 ≤ z →
       5*X t z + max (H t 0) (Y t z)/17 < t ∧ 4*X t z + H t z/2 < t) ∧
    (3/1000 ≤ z → 4*X t z + max (H t 0) (Y t z)/17 < t) ∧
    (z ≤ 1/100 → 7*t-2 > 0 ∧ 1/2-2*t+6*z < 0 ∧ 3/2-6*t+5*z < 0) := by
  unfold X H Y
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    constructor
    · rw [max_def]
      split <;> linarith
    · linarith
  · intro hz
    rw [max_def]
    split <;> linarith
  · intro hz
    exact ⟨by linarith, by linarith, by linarith⟩

/-- All seven terms of (27) after accounting for arc multiplicity. -/
theorem direction_regular {t z : ℝ} (ht : 19/65 ≤ t)
    (hz : 0 ≤ z) (hz' : z ≤ 3/1000) :
    let x := X t z
    let w := err t z
    let k := tube t z
    let r := max (H t 0) (Y t z)/17
    11*x/3 + r < t ∧
    19*x/6 + r < t ∧
    9*x/2 + w + r < t ∧
    14*x/3 + k - 1/40 + r < t ∧
    6*x + w + k - 1/40 + r < t ∧
    1/8 + 3*x/2 + r < t ∧
    1/10 + 3*x + k + r < t := by
  dsimp only [X, err, tube, H, Y]
  rw [max_def]
  split <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end
end Pierce
