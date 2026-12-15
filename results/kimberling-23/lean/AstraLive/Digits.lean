import AstraLive.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SpecialNumbers

noncomputable def phase (x : ℝ) (u : ℤ) : ℝ := Int.fract (-x * u)

def Near (m : ℕ) (x : ℝ) (u : ℤ) : Prop :=
  let X := bits x m
  let v := residue m X u
  v ≤ X + radius m + 1 ∨ modulus m - radius m ≤ v

private lemma rad_real (m : ℕ) : (radius m : ℝ) = 2 ^ m := by
  simp [radius]

private lemma mod_pos (m : ℕ) : 0 < modulus m := by
  have h : (0 : ℤ) < 2 ^ m := pow_pos (by decide) _
  exact mul_pos h h

private lemma bounds (m : ℕ) (x : ℝ) :
    (bits x m : ℝ) ≤ modulus m * x ∧
    (modulus m : ℝ) * x ≤ bits x m + 1 :=
  ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- The residue is precise to within one radius, up to whole turns. -/
private lemma approx (m : ℕ) (x : ℝ) (u : ℤ) (small : |u| ≤ radius m) :
    let v := residue m (bits x m) u
    0 ≤ (v : ℝ) ∧ (v : ℝ) < modulus m ∧
    ∃ k : ℤ, |(v : ℝ) - modulus m * phase x u - modulus m * (k : ℝ)| ≤ radius m := by
  let M := modulus m
  let X := bits x m
  let v := residue m X u
  have hm : 0 < M := mod_pos _
  refine ⟨Int.cast_nonneg (Int.emod_nonneg _ hm.ne'),
    Int.cast_lt.mpr (Int.emod_lt_of_pos _ hm), ?_⟩
  let q := (-X*u) / M
  let f := ⌊-x * (u : ℝ)⌋
  have hv : v + M*q = -X*u := Int.emod_add_mul_ediv _ _
  have hc : (v : ℝ) + M * (q : ℝ) = -(X : ℝ) * u := by exact_mod_cast hv
  refine ⟨f - q, ?_⟩
  have identity : (v : ℝ) - M * phase x u - M * ((f - q : ℤ) : ℝ) =
      ((M : ℝ) * x - X) * u := by
    rw [Int.cast_sub]
    change (v : ℝ) - M * (-x * u - f) - M * ((f : ℝ) - q) = _
    linarith only [hc]
  rw [identity, abs_mul]
  have e : 0 ≤ (M : ℝ) * x - X := sub_nonneg.mpr (bounds m x).1
  have e' : (M : ℝ) * x - X ≤ 1 := by linarith only [(bounds m x).2]
  rw [abs_of_nonneg e]
  calc
    _ ≤ 1 * |(u : ℝ)| := mul_le_mul_of_nonneg_right e' (abs_nonneg _)
    _ ≤ (radius m : ℝ) := by rw [one_mul, ← Int.cast_abs]; exact Int.cast_le.mpr small

lemma near_of_phase (m : ℕ) (x : ℝ) (u : ℤ) (small : |u| ≤ radius m)
    (good : phase x u ≤ x) : Near m x u := by
  have hp : (0 : ℝ) < modulus m := Int.cast_pos.mpr (mod_pos m)
  obtain ⟨_, _, k, hk⟩ := approx m x u small
  obtain ⟨hl, hu⟩ := abs_le.mp hk
  rcases le_or_gt k 0 with h | h
  · left
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast h
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_add, Int.cast_add, Int.cast_one]
    linarith only [hu, mul_nonpos_of_nonneg_of_nonpos hp.le hk',
      mul_le_mul_of_nonneg_left good hp.le, (bounds m x).2]
  · right
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hz : 0 ≤ phase x u := Int.fract_nonneg _
    apply (Int.cast_le (R := ℝ)).mp
    rw [Int.cast_sub]
    linarith only [hl, mul_nonneg hp.le hz, mul_le_mul_of_nonneg_left hk' hp.le]

private lemma resolution (u : ℤ) (ε : ℝ) (h : 0 < ε) :
    ∃ n : ℕ, ∀ m ≥ n, |u| ≤ radius m ∧
      2 * (radius m : ℝ) + 1 < modulus m * ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|u| : ℤ) (by decide : (1 : ℤ) < 2)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3 / ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max n k, ?_⟩
  intro m hm
  refine ⟨hn.le.trans (pow_le_pow_right₀ (by decide) ((le_max_left n k).trans hm)), ?_⟩
  have hr : (1 : ℝ) ≤ radius m := by
    rw [rad_real]
    exact one_le_pow₀ (by norm_num)
  have he : 3 / ε < (radius m : ℝ) := by
    rw [rad_real]
    exact hk.trans_le (pow_le_pow_right₀ (by norm_num) ((le_max_right n k).trans hm))
  have hi := mul_lt_mul_of_pos_left ((div_lt_iff₀ h).mp he) (lt_of_lt_of_le zero_lt_one hr)
  unfold modulus
  rw [Int.cast_mul]
  linarith only [hi, hr]

/-- A strict violation eventually misses both acceptance intervals, forever. -/
lemma not_near_of_bad (x : ℝ) (hx : 0 ≤ x) (u : ℤ) (bad : x < phase x u) :
    ∃ n, ∀ m ≥ n, |u| ≤ radius m ∧ ¬ Near m x u := by
  have pos : 0 < min (phase x u - x) (1 - phase x u) :=
    lt_min (sub_pos.mpr bad) (sub_pos.mpr (Int.fract_lt_one _))
  obtain ⟨n, hf⟩ := resolution u _ pos
  refine ⟨n, ?_⟩
  intro m hm
  obtain ⟨small, he⟩ := hf m hm
  refine ⟨small, ?_⟩
  have hp : (0 : ℝ) < modulus m := Int.cast_pos.mpr (mod_pos m)
  obtain ⟨hv, hv', k, hk⟩ := approx m x u small
  obtain ⟨hl, hu⟩ := abs_le.mp hk
  have gl := he.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le)
  have gr := he.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le)
  have hn := (abs_nonneg _).trans hk
  have kk : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith only [hu, gr, hv, hn, mul_le_mul_of_nonneg_left h' hp.le]
    · exact h
    · have h' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      linarith only [hl, gl, hv', hn, mul_nonneg hp.le hx,
        mul_le_mul_of_nonneg_left h' hp.le]
  subst k
  simp only [Int.cast_zero, mul_zero, sub_zero] at hl hu
  rintro (h | h)
  · have h' := (Int.cast_le (R := ℝ)).mpr h
    rw [Int.cast_add, Int.cast_add, Int.cast_one] at h'
    linarith only [hl, gl, (bounds m x).1, h']
  · have h' := (Int.cast_le (R := ℝ)).mpr h
    rw [Int.cast_sub] at h'
    linarith only [hu, gr, h']

end SpecialNumbers
