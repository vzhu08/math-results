module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- A continuous envelope for the ternary counterexample. We take eighth
   powers throughout the algebraic part to keep the slopes integral. -/
@[expose] public section
noncomputable section
namespace Tafula
open Real

def q (i : ℕ) : ℕ := 2 ^ (8 ^ i)

theorem q_large (i : ℕ) : i < q i := by
  apply Nat.lt_of_lt_of_le Nat.lt_two_pow_self
  exact Nat.pow_le_pow_right (by decide) (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (by decide : 2 ≤ 8) i))

theorem q_mono : Monotone q := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

theorem q_next (i : ℕ) : q (i+1) = q i ^ 8 := by
  unfold q
  rw [pow_succ, pow_mul]

theorem q_one (i : ℕ) : 1 ≤ (q i : ℝ) := by
  exact_mod_cast (show 1 ≤ q i from lt_of_le_of_lt (Nat.zero_le i) (q_large i))

def piece (x : ℝ) : ℕ → ℝ
  | 0 => x^3
  | i+1 => min ((q i : ℝ)^14 * x) (x^16 / (q i : ℝ)^16)

def G (x : ℝ) := ⨆ i, piece x i
def f (x : ℝ) := G x ^ ((8:ℝ)⁻¹)

theorem piece_le {x : ℝ} (hx : 1 ≤ x) (i : ℕ) : piece x i ≤ x^8 := by
  have xp : 0 < x := by linarith
  cases i with
  | zero => exact pow_le_pow_right₀ hx (by decide : 3 ≤ 8)
  | succ i =>
    simp only [piece]
    have qp : (0:ℝ) < q i := lt_of_lt_of_le zero_lt_one (q_one i)
    rcases le_total ((q i : ℝ)^2) x with h|h
    · apply min_le_of_left_le
      calc
        _ = ((q i : ℝ)^2)^7 * x := by ring
        _ ≤ x^7 * x := by gcongr
        _ = x^8 := by ring
    · apply min_le_of_right_le
      rw [div_le_iff₀ (by positivity)]
      calc
        _ = x^8 * x^8 := by ring
        _ ≤ x^8 * ((q i : ℝ)^2)^8 := by gcongr
        _ = x^8 * (q i : ℝ)^16 := by ring

theorem piece_bound {x : ℝ} (hx : 1 ≤ x) (i : ℕ) : piece x i ≤ G x :=
  le_ciSup (show BddAbove (Set.range (piece x)) from
    ⟨x^8, by rintro _ ⟨j,rfl⟩; exact piece_le hx j⟩) i

theorem floor_bound {x : ℝ} (hx : 1 ≤ x) : x^3 ≤ G x := piece_bound hx 0

theorem G_pos {x : ℝ} (hx : 1 ≤ x) : 0 < G x := by
  have : 0 < x := by linarith
  exact lt_of_lt_of_le (by positivity) (floor_bound hx)

theorem f_pos {x : ℝ} (hx : 1 ≤ x) : 0 < f x :=
  Real.rpow_pos_of_pos (G_pos hx) _

theorem f_pow {x : ℝ} (hx : 1 ≤ x) : f x ^ 8 = G x := by
  simpa [f] using Real.rpow_inv_natCast_pow (G_pos hx).le (by decide : (8:ℕ) ≠ 0)

theorem f_le {x : ℝ} (hx : 1 ≤ x) : f x ≤ x := by
  apply (pow_le_pow_iff_left₀ (f_pos hx).le (by linarith) (by decide : (8:ℕ) ≠ 0)).mp
  rw [f_pow hx]
  exact ciSup_le (piece_le hx)

theorem f_peak (i : ℕ) : f ((q i : ℝ)^2) = (q i : ℝ)^2 := by
  have hx := one_le_pow₀ (q_one i) (n := 2)
  have qp : (0:ℝ) < q i := lt_of_lt_of_le zero_lt_one (q_one i)
  refine le_antisymm (f_le hx) ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (f_pos hx).le
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [f_pow hx]
  apply le_trans _ (piece_bound hx (i+1))
  simp only [piece, le_min_iff]
  constructor
  · exact le_of_eq (by ring)
  · rw [le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)

theorem f_valley (i : ℕ) {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 2*(q i : ℝ)^8) :
    f x ≤ 4*(q i : ℝ)^3 := by
  have xp : 0 < x := by linarith
  have hi := q_one i
  apply (pow_le_pow_iff_left₀ (f_pos hx).le (by positivity)
    (by decide : (8:ℕ) ≠ 0)).mp
  rw [f_pow hx]
  apply ciSup_le
  intro j
  cases j with
  | zero =>
    change x^3 ≤ _
    calc
      _ ≤ (2*(q i : ℝ)^8)^3 := by gcongr
      _ = 8*(q i : ℝ)^24 := by ring
      _ ≤ 65536*(q i : ℝ)^24 := by gcongr; norm_num
      _ = _ := by ring
  | succ j =>
    simp only [piece]
    rcases le_or_gt j i with h|h
    · apply min_le_of_left_le
      calc
        _ ≤ (q i : ℝ)^14 * (2*(q i : ℝ)^8) := by gcongr; exact q_mono h
        _ = 2*(q i : ℝ)^22 := by ring
        _ ≤ 65536*(q i : ℝ)^24 := by gcongr <;> norm_num
        _ = _ := by ring
    · apply min_le_of_right_le
      have hji : (q i : ℝ)^8 ≤ q j := by
        exact_mod_cast (q_next i ▸ q_mono (show i+1 ≤ j from h) : q i ^ 8 ≤ q j)
      have : 0 < (q j : ℝ) := lt_of_lt_of_le zero_lt_one (q_one j)
      rw [div_le_iff₀ (by positivity)]
      calc
        _ ≤ (2*(q i : ℝ)^8)^16 := by gcongr
        _ = 65536 * ((q i : ℝ)^8)^16 := by ring
        _ ≤ (65536 * (q i : ℝ)^24) * (q j : ℝ)^16 := by
          have hq := one_le_pow₀ hi (n := 24)
          gcongr
          nlinarith
        _ = _ := by ring

end Tafula
