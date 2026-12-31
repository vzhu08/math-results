import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem JacobiNAG.five_nodes :
    let p₁ : ℝ → ℝ := fun z => z - 8 / 9
    let p₂ : ℝ → ℝ := fun z => (z - 32 / 45) * p₁ z - 17 / 1539
    let p₃ : ℝ → ℝ := fun z => (z - 32 / 55) * p₂ z - 108 / 3325 * p₁ z
    let T : ℝ → ℝ := fun z => (z ^ 2 - 1 / 4) * p₃ z - 1083 / 19481 * z * p₂ z
    ∃ x₁ x₂ y₁ y₂ y₃ y₄ y₅ : ℝ,
      -1 < x₁ ∧ x₁ < x₂ ∧ x₂ < 1 ∧
      -1 < y₁ ∧ y₁ < y₂ ∧ y₂ < y₃ ∧ y₃ < y₄ ∧ y₄ < y₅ ∧ y₅ < 1 ∧
      y₃ < 3 / 5 ∧ 3 / 5 < x₁ ∧
      (∀ z, p₂ z = 0 ↔ z = x₁ ∨ z = x₂) ∧
      (∀ z, T z = 0 ↔ z = y₁ ∨ z = y₂ ∨ z = y₃ ∨ z = y₄ ∨ z = y₅) := by
  intro p₁ p₂ p₃ T
  -- Isolate seven distinct roots in the two lists by exact endpoint signs.
  have cp : Continuous p₂ := by unfold p₂ p₁; continuity
  have ct : Continuous T := by unfold T p₃ p₂ p₁; continuity
  obtain ⟨x₁, ⟨hx₁, hx₁'⟩, rx₁⟩ :=
    intermediate_value_Ioo' (show (3/5:ℝ) ≤ 7/10 by norm_num) cp.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (p₂ (7/10)) (p₂ (3/5)) by
        norm_num [Set.mem_Ioo, p₂, p₁])
  obtain ⟨x₂, ⟨hx₂, hx₂'⟩, rx₂⟩ :=
    intermediate_value_Ioo (show (7/10:ℝ) ≤ 1 by norm_num) cp.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (p₂ (7/10)) (p₂ 1) by
        norm_num [Set.mem_Ioo, p₂, p₁])
  obtain ⟨y₁, ⟨hy₁, hy₁'⟩, ry₁⟩ :=
    intermediate_value_Ioo (show ((-1):ℝ) ≤ (-1/2) by norm_num) ct.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (T (-1)) (T (-1/2)) by
        norm_num [Set.mem_Ioo, T, p₃, p₂, p₁])
  obtain ⟨y₂, ⟨hy₂, hy₂'⟩, ry₂⟩ :=
    intermediate_value_Ioo' (show ((-1/2):ℝ) ≤ (1/2) by norm_num) ct.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (T (1/2)) (T (-1/2)) by
        norm_num [Set.mem_Ioo, T, p₃, p₂, p₁])
  obtain ⟨y₃, ⟨hy₃, hy₃'⟩, ry₃⟩ :=
    intermediate_value_Ioo (show ((1/2):ℝ) ≤ (3/5) by norm_num) ct.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (T (1/2)) (T (3/5)) by
        norm_num [Set.mem_Ioo, T, p₃, p₂, p₁])
  obtain ⟨y₄, ⟨hy₄, hy₄'⟩, ry₄⟩ :=
    intermediate_value_Ioo' (show ((3/5):ℝ) ≤ (9/10) by norm_num) ct.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (T (9/10)) (T (3/5)) by
        norm_num [Set.mem_Ioo, T, p₃, p₂, p₁])
  obtain ⟨y₅, ⟨hy₅, hy₅'⟩, ry₅⟩ :=
    intermediate_value_Ioo (show ((9/10):ℝ) ≤ 1 by norm_num) ct.continuousOn
      (show (0:ℝ) ∈ Set.Ioo (T (9/10)) (T 1) by
        norm_num [Set.mem_Ioo, T, p₃, p₂, p₁])
  have xx := lt_trans hx₁' hx₂
  have ab := lt_trans hy₁' hy₂
  have bc := lt_trans hy₂' hy₃
  have cd := lt_trans hy₃' hy₄
  have de := lt_trans hy₄' hy₅

  -- Divide out a known root of each monic polynomial. Ordered roots
  -- survive in the quotient, so the list exhausts all real zeros.
  have roots2 (a b u v : ℝ)
      (huv : u < v)
      (ru : u ^ 2 + a * u + b = 0)
      (rv : v ^ 2 + a * v + b = 0) :
      ∀ z : ℝ, z ^ 2 + a * z + b = 0 ↔ z = u ∨ z = v := by
    let a₁ := a + u
    have h (z : ℝ) : z ^ 2 + a * z + b = 0 ↔ z = u ∨ z + a₁ = 0 := by
      have hh : z ^ 2 + a * z + b = (z - u) * (z + a₁) := by
        calc
          _ = (z ^ 2 + a * z + b) - (u ^ 2 + a * u + b) := by rw [ru, sub_zero]
          _ = _ := by unfold a₁; ring
      rw [hh, mul_eq_zero, sub_eq_zero]
    have rv₁ := ((h v).mp rv).resolve_left (huv).ne'
    intro z
    rw [h z, show z + a₁ = z - v by linarith only [rv₁], sub_eq_zero]

  have roots3 (a b c u v w : ℝ)
      (huv : u < v) (hvw : v < w)
      (ru : u ^ 3 + a * u ^ 2 + b * u + c = 0)
      (rv : v ^ 3 + a * v ^ 2 + b * v + c = 0)
      (rw : w ^ 3 + a * w ^ 2 + b * w + c = 0) :
      ∀ z : ℝ, z ^ 3 + a * z ^ 2 + b * z + c = 0 ↔ z = u ∨ z = v ∨ z = w := by
    let a₁ := a + u
    let b₁ := b + u * a₁
    have h (z : ℝ) : z ^ 3 + a * z ^ 2 + b * z + c = 0 ↔ z = u ∨ z ^ 2 + a₁ * z + b₁ = 0 := by
      have hh : z ^ 3 + a * z ^ 2 + b * z + c = (z - u) * (z ^ 2 + a₁ * z + b₁) := by
        calc
          _ = (z ^ 3 + a * z ^ 2 + b * z + c) - (u ^ 3 + a * u ^ 2 + b * u + c) := by rw [ru, sub_zero]
          _ = _ := by unfold b₁ a₁; ring
      rw [hh, mul_eq_zero, sub_eq_zero]
    have rv₁ := ((h v).mp rv).resolve_left (huv).ne'
    have rw₁ := ((h w).mp rw).resolve_left (huv.trans hvw).ne'
    intro z
    rw [h z, roots2 a₁ b₁ v w hvw rv₁ rw₁ z]

  have roots4 (a b c d u v w s : ℝ)
      (huv : u < v) (hvw : v < w) (hws : w < s)
      (ru : u ^ 4 + a * u ^ 3 + b * u ^ 2 + c * u + d = 0)
      (rv : v ^ 4 + a * v ^ 3 + b * v ^ 2 + c * v + d = 0)
      (rw : w ^ 4 + a * w ^ 3 + b * w ^ 2 + c * w + d = 0)
      (rs : s ^ 4 + a * s ^ 3 + b * s ^ 2 + c * s + d = 0) :
      ∀ z : ℝ, z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d = 0 ↔ z = u ∨ z = v ∨ z = w ∨ z = s := by
    let a₁ := a + u
    let b₁ := b + u * a₁
    let c₁ := c + u * b₁
    have h (z : ℝ) : z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d = 0 ↔
        z = u ∨ z ^ 3 + a₁ * z ^ 2 + b₁ * z + c₁ = 0 := by
      have hh : z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d =
          (z - u) * (z ^ 3 + a₁ * z ^ 2 + b₁ * z + c₁) := by
        calc
          _ = (z ^ 4 + a * z ^ 3 + b * z ^ 2 + c * z + d) -
                (u ^ 4 + a * u ^ 3 + b * u ^ 2 + c * u + d) := by rw [ru, sub_zero]
          _ = _ := by unfold c₁ b₁ a₁; ring
      rw [hh, mul_eq_zero, sub_eq_zero]
    have rv₁ := ((h v).mp rv).resolve_left (huv).ne'
    have rw₁ := ((h w).mp rw).resolve_left (huv.trans hvw).ne'
    have rs₁ := ((h s).mp rs).resolve_left ((huv.trans hvw).trans hws).ne'
    intro z
    rw [h z, roots3 a₁ b₁ c₁ v w s hvw hws rv₁ rw₁ rs₁ z]

  have roots5 (a b c d e u v w s t : ℝ)
      (huv : u < v) (hvw : v < w) (hws : w < s) (hst : s < t)
      (ru : u ^ 5 + a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e = 0)
      (rv : v ^ 5 + a * v ^ 4 + b * v ^ 3 + c * v ^ 2 + d * v + e = 0)
      (rw : w ^ 5 + a * w ^ 4 + b * w ^ 3 + c * w ^ 2 + d * w + e = 0)
      (rs : s ^ 5 + a * s ^ 4 + b * s ^ 3 + c * s ^ 2 + d * s + e = 0)
      (rt : t ^ 5 + a * t ^ 4 + b * t ^ 3 + c * t ^ 2 + d * t + e = 0) :
      ∀ z : ℝ, z ^ 5 + a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0 ↔
        z = u ∨ z = v ∨ z = w ∨ z = s ∨ z = t := by
    let a₁ := a + u
    let b₁ := b + u * a₁
    let c₁ := c + u * b₁
    let d₁ := d + u * c₁
    have h (z : ℝ) : z ^ 5 + a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e = 0 ↔
        z = u ∨ z ^ 4 + a₁ * z ^ 3 + b₁ * z ^ 2 + c₁ * z + d₁ = 0 := by
      have hh : z ^ 5 + a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e =
          (z - u) * (z ^ 4 + a₁ * z ^ 3 + b₁ * z ^ 2 + c₁ * z + d₁) := by
        calc
          _ = (z ^ 5 + a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e) -
                (u ^ 5 + a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e) := by rw [ru, sub_zero]
          _ = _ := by unfold d₁ c₁ b₁ a₁; ring
      rw [hh, mul_eq_zero, sub_eq_zero]
    have rv₁ := ((h v).mp rv).resolve_left (huv).ne'
    have rw₁ := ((h w).mp rw).resolve_left (huv.trans hvw).ne'
    have rs₁ := ((h s).mp rs).resolve_left ((huv.trans hvw).trans hws).ne'
    have rt₁ := ((h t).mp rt).resolve_left (((huv.trans hvw).trans hws).trans hst).ne'
    intro z
    rw [h z, roots4 a₁ b₁ c₁ d₁ v w s t hvw hws hst rv₁ rw₁ rs₁ rt₁ z]

  -- Apply the factorizations to the expanded Jacobi and NAG recurrences.
  have hp (z : ℝ) : p₂ z = z ^ 2 + (-8 / 5) * z + 59 / 95 := by
    unfold p₂ p₁
    ring
  have ht (z : ℝ) : T z = z ^ 5 + (-24 / 11) * z ^ 4 + (13513 / 11132) * z ^ 3 +
      (5882 / 19481) * z ^ 2 + (-161457 / 389620) * z + 32 / 385 := by
    unfold T p₃ p₂ p₁
    ring
  rw [hp] at rx₁ rx₂
  rw [ht] at ry₁ ry₂ ry₃ ry₄ ry₅
  refine ⟨x₁, x₂, y₁, y₂, y₃, y₄, y₅, by linarith only [hx₁], xx, hx₂',
    hy₁, ab, bc, cd, de, hy₅', hy₃', hx₁, ?_, ?_⟩
  · intro z
    rw [hp]
    exact roots2 _ _ _ _ xx rx₁ rx₂ z
  · intro z
    rw [ht]
    exact roots5 _ _ _ _ _ _ _ _ _ _ ab bc cd de ry₁ ry₂ ry₃ ry₄ ry₅ z
