import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Archimedean

lemma ilPropagate (P : ℝ → Prop) (T : ℝ) (ht : 0 < T)
    (hbase : ∀ h : ℝ, T ≤ h → h ≤ 2*T → P h)
    (hstep : ∀ h : ℝ, T ≤ h → P h → P (2*h)) :
    ∀ h : ℝ, T ≤ h → P h := by
  have band (n : ℕ) : ∀ h : ℝ, T ≤ h → h ≤ ((n : ℝ) + 2) * T → P h := by
    induction n with
    | zero =>
      intro h hh hmax
      rw [Nat.cast_zero, zero_add] at hmax
      exact hbase h hh hmax
    | succ n ih =>
      intro h hh hmax
      rw [Nat.cast_succ] at hmax
      rcases le_or_gt h (2*T) with hsmall | hlarge
      · exact hbase h hh hsmall
      · have hlo : T ≤ h / 2 := by linarith only [hlarge]
        have hhi : h / 2 ≤ ((n : ℝ) + 2) * T := by
          have hn : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) ht.le
          nlinarith only [hn, ht, hmax]
        have hp := hstep (h / 2) hlo (ih (h / 2) hlo hhi)
        rw [show 2 * (h / 2) = h by ring] at hp
        exact hp
  intro h hh
  obtain ⟨n, hn⟩ := exists_nat_gt (h / T)
  have hlt : h < (n : ℝ) * T := (div_lt_iff₀ ht).mp hn
  exact band n h hh (by nlinarith only [hlt, ht])

lemma ilEstimate (e w : ℝ → ℝ) (L T B : ℝ) (ht : 0 < T) (hb : 1 ≤ B)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ h : ℝ, R ≤ h → |w h - 2*L| ≤ ε)
    (hw1 : ∀ h : ℝ, T ≤ h → |w h - 2*L| ≤ 1)
    (hbase : ∀ h : ℝ, T ≤ h → h ≤ 2*T → e h ≤ B)
    (hstep : ∀ h : ℝ, 0 < h → 4*e (2*h) ≤ 2*e h + |w h - 2*L|) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ h : ℝ, R ≤ h → e h ≤ ε := by
  have hall : ∀ h : ℝ, T ≤ h → e h ≤ B := by
    refine ilPropagate (fun h => e h ≤ B) T ht hbase ?_
    intro h hh ih
    linarith only [hb, ih, hstep h (ht.trans_le hh), hw1 h hh]
  intro ε hε
  obtain ⟨S, _, hs⟩ := hw ε hε
  let R := max T S
  have htr : T ≤ R := le_max_left _ _
  have hsr : S ≤ R := le_max_right _ _
  have hr : 0 < R := ht.trans_le htr
  have hbn : 0 ≤ B := by linarith only [hb]
  have hweighted : ∀ h : ℝ, R ≤ h → 2*h*e h ≤ h*ε + 4*R*B := by
    refine ilPropagate (fun h => 2*h*e h ≤ h*ε + 4*R*B) R hr ?_ ?_
    · intro h hh h2
      have hpos : 0 < h := hr.trans_le hh
      have he := mul_le_mul_of_nonneg_left (hall h (htr.trans hh)) hpos.le
      have hB := mul_le_mul_of_nonneg_right h2 hbn
      nlinarith only [he, hB, mul_nonneg hpos.le hε.le]
    · intro h hh ih
      have hpos : 0 < h := hr.trans_le hh
      have he : 4*e (2*h) ≤ 2*e h + ε :=
        (hstep h hpos).trans (add_le_add le_rfl (hs h (hsr.trans hh)))
      nlinarith only [ih, mul_le_mul_of_nonneg_left he hpos.le]
  refine ⟨max R (4*R*B / ε), hr.trans_le (le_max_left _ _), ?_⟩
  intro h hh
  have hrh : R ≤ h := (le_max_left _ _).trans hh
  have htail : 4*R*B ≤ h*ε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hh)
  apply le_of_not_gt
  intro hgt
  have hlt := mul_lt_mul_of_pos_left hgt (hr.trans_le hrh)
  nlinarith only [hweighted h hrh, htail, hlt]

theorem AstraLive.mixedCriterion
    (p q r : ℝ → ℝ) (c L : ℝ) :
    let m := fun h : ℝ => (r h - p h - q h + c) / h ^ 2
    let d := fun (a : ℝ → ℝ) (h : ℝ) => (a (2*h) - 2*a h + c) / h ^ 2
    let w := fun h : ℝ => d r h - d p h - d q h
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ h : ℝ, R ≤ h → |w h - 2*L| ≤ ε) →
    ((∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ h : ℝ, R ≤ h → |m h - L| ≤ ε) ↔
      ∃ T B : ℝ, 0 < T ∧ 1 ≤ B ∧
        (∀ h : ℝ, T ≤ h → |w h - 2*L| ≤ 1) ∧
        (∀ h : ℝ, T ≤ h → h ≤ 2*T → |m h - L| ≤ B)) := by
  intro m d w hw
  constructor
  · intro hm
    obtain ⟨R, hR, hwR⟩ := hw 1 one_pos
    obtain ⟨S, hS, hmS⟩ := hm 1 one_pos
    refine ⟨R + S, 1, add_pos hR hS, le_rfl, ?_, ?_⟩
    · intro h hh
      exact hwR h (by linarith only [hh, hS])
    · intro h hh _
      exact hmS h (by linarith only [hh, hR])
  · rintro ⟨T, B, ht, hb, hw1, hbase⟩
    refine ilEstimate (fun h => |m h - L|) w L T B ht hb hw hw1 hbase ?_
    intro h hh
    have hcenter : 4 * (m (2*h) - L) = 2 * (m h - L) + (w h - 2*L) := by
      dsimp only [m, w, d]
      field_simp <;> ring
    calc
      4 * |m (2*h) - L| = |4 * (m (2*h) - L)| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      _ = |2 * (m h - L) + (w h - 2*L)| := by rw [hcenter]
      _ ≤ |2 * (m h - L)| + |w h - 2*L| := abs_add_le _ _
      _ = 2 * |m h - L| + |w h - 2*L| := by
        rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
