import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace LogMoment.Deviation

def unit : ℤ := 10^17

structure Box where
  lo : ℤ
  hi : ℤ

namespace Box

def exactInt (a : ℤ) : Box := ⟨a*unit, a*unit⟩
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩

def mul (a b : Box) : Box :=
  let x := a.lo*b.lo
  let y := a.lo*b.hi
  let z := a.hi*b.lo
  let t := a.hi*b.hi
  ⟨min (min x y) (min z t) / unit, -(-max (max x y) (max z t) / unit)⟩

def inv (a : Box) : Box :=
  ⟨(unit*unit) / a.hi, -(-(unit*unit) / a.lo)⟩

def Holds (a : Box) (x : ℝ) : Prop :=
  (a.lo:ℝ) ≤ x * unit ∧ x * unit ≤ (a.hi:ℝ)

lemma unit_pos : (0:ℝ) < unit := by norm_num [unit]

variable {a b : Box} {x y : ℝ}

lemma int_holds (n : ℤ) : (exactInt n).Holds n := by
  simp [Holds, exactInt]

lemma Holds.negate (h : a.Holds x) : a.neg.Holds (-x) := by
  simp only [Holds, neg, Int.cast_neg, neg_mul, neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

lemma Holds.plus (h : a.Holds x) (k : b.Holds y) : (a.add b).Holds (x+y) := by
  simp only [Holds, add, Int.cast_add, add_mul]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

private lemma endpoint {l h t : ℝ} (ht : l ≤ t ∧ t ≤ h) (v : ℝ) :
    min (v*l) (v*h) ≤ v*t ∧ v*t ≤ max (v*l) (v*h) := by
  rcases le_total 0 v with hv | hv
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left ht.1 hv),
      le_max_of_le_right (mul_le_mul_of_nonneg_left ht.2 hv)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left ht.2 hv),
      le_max_of_le_left (mul_le_mul_of_nonpos_left ht.1 hv)⟩

private lemma corners {l h t u v s : ℝ} (ht : l ≤ t ∧ t ≤ h) (hs : u ≤ s ∧ s ≤ v) :
    min (min (l*u) (l*v)) (min (h*u) (h*v)) ≤ t*s ∧
    t*s ≤ max (max (l*u) (l*v)) (max (h*u) (h*v)) := by
  have hl := endpoint hs l
  have hh := endpoint hs h
  rcases le_total 0 s with h0 | h0
  · exact ⟨min_le_of_left_le (hl.1.trans (mul_le_mul_of_nonneg_right ht.1 h0)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right ht.2 h0).trans hh.2)⟩
  · exact ⟨min_le_of_right_le (hh.1.trans (mul_le_mul_of_nonpos_right ht.2 h0)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right ht.1 h0).trans hl.2)⟩

private lemma round_down (n m : ℤ) (hm : (0:ℝ) < m) :
    ((n / m : ℤ) : ℝ) * m ≤ n := by
  exact_mod_cast Int.ediv_mul_le n (Int.cast_pos.mp hm).ne'

lemma Holds.times (h : a.Holds x) (k : b.Holds y) : (a.mul b).Holds (x*y) := by
  have hc := corners (show (a.lo:ℝ) ≤ x * unit ∧ x * unit ≤ (a.hi:ℝ) from h)
    (show (b.lo:ℝ) ≤ y * unit ∧ y * unit ≤ (b.hi:ℝ) from k)
  unfold Holds mul
  dsimp only
  constructor
  · apply (mul_le_mul_iff_left₀ unit_pos).mp
    apply (round_down _ _ unit_pos).trans
    simp only [Int.cast_min, Int.cast_mul]
    exact hc.1.trans (le_of_eq (by ring))
  · rw [Int.cast_neg, le_neg]
    apply (mul_le_mul_iff_left₀ unit_pos).mp
    apply (round_down _ _ unit_pos).trans
    simp only [Int.cast_neg, Int.cast_max, Int.cast_mul, neg_mul, neg_le_neg_iff]
    exact le_trans (le_of_eq (by ring)) hc.2

lemma Holds.inverse (h : a.Holds x) (hp : 0 < a.lo) : a.inv.Holds x⁻¹ := by
  have hlo : (0:ℝ) < a.lo := Int.cast_pos.mpr hp
  have hu := unit_pos
  have hx : 0 < x := pos_of_mul_pos_left (hlo.trans_le h.1) hu.le
  have hi := (hlo.trans_le h.1).trans_le h.2
  have hid : x⁻¹ * (unit:ℝ) * (x * unit) = (unit:ℝ) * unit := by
    field_simp
  unfold Holds inv
  dsimp only
  constructor
  · apply (mul_le_mul_iff_left₀ hi).mp
    apply (round_down _ _ hi).trans
    rw [Int.cast_mul, ← hid]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)
  · rw [Int.cast_neg, le_neg]
    apply (mul_le_mul_iff_left₀ hlo).mp
    apply (round_down _ _ hlo).trans
    rw [Int.cast_neg, Int.cast_mul, ← hid, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)

end Box
end LogMoment.Deviation
