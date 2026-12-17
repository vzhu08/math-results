import Mathlib.Analysis.SpecialFunctions.Arcosh
import AstraLive.Tilt

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

private theorem rotate (p d l : ℝ) (hp : 0 < p) (hl : 0 < l)
    (he : l^2 = d^2+p^2) :
    ∃ a b : ℝ, a^2+b^2 = 1 ∧ l*(a^2-b^2) = d ∧ 2*l*a*b = p := by
  have h2 : 0 < 2 * l := by linarith only [hl]
  have hd : |d| ≤ l := by
    calc
      |d| = √(d ^ 2) := (Real.sqrt_sq_eq_abs d).symm
      _ ≤ √(l ^ 2) := Real.sqrt_le_sqrt (by linarith only [he, sq_nonneg p])
      _ = l := Real.sqrt_sq hl.le
  have hplus : 0 ≤ (l + d) / (2 * l) :=
    div_nonneg (by linarith only [(abs_le.mp hd).1]) h2.le
  have hminus : 0 ≤ (l - d) / (2 * l) :=
    div_nonneg (sub_nonneg.mpr (abs_le.mp hd).2) h2.le
  let a := √((l + d) / (2 * l))
  let b := √((l - d) / (2 * l))
  have ha : a ^ 2 * (2 * l) = l + d := by
    unfold a
    rw [Real.sq_sqrt hplus, div_mul_cancel₀ _ h2.ne']
  have hb : b ^ 2 * (2 * l) = l - d := by
    unfold b
    rw [Real.sq_sqrt hminus, div_mul_cancel₀ _ h2.ne']
  refine ⟨a, b, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ h2.ne'
    rw [add_mul, ha, hb]
    ring
  · linarith only [ha, hb]
  · have hsq : (2 * l * a * b) ^ 2 = p ^ 2 := by
      calc
        (2 * l * a * b) ^ 2 = (a ^ 2 * (2 * l)) * (b ^ 2 * (2 * l)) := by ring
        _ = (l + d) * (l - d) := by rw [ha, hb]
        _ = p ^ 2 := by linarith only [he]
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hab : 0 ≤ 2 * l * a * b :=
      mul_nonneg (mul_nonneg h2.le ha0) hb0
    calc
      2 * l * a * b = √((2 * l * a * b) ^ 2) := (Real.sqrt_sq hab).symm
      _ = √(p ^ 2) := congrArg Real.sqrt hsq
      _ = p := Real.sqrt_sq hp.le

private theorem fix (a b : ℝ) (hab : a^2+b^2 = 1) :
    act (localProb (r := r)) (kernel a b (-a)) = localProb := by
  apply orthogonal
  intro x y
  simp only [kernel,Bool.false_eq_true,ite_false,ite_true]
  linear_combination (x^2+y^2)*hab

private theorem mat (a b d p w : ℝ) (h : a^2+b^2 = 1)
    (hd : sinh w * (a^2-b^2) = d) (hp : 2 * sinh w * a * b = p) :
    sandwich (kernel a b (-a)) (D w) = kernel (cosh w + d) p (cosh w - d) := by
  rw [← hd,← hp]
  funext i k
  cases i <;> cases k <;> simp [kernel,D,sandwich,cosh_eq,sinh_eq] <;>
    first | ring1 | linear_combination (exp w + exp (-w))/2*h

theorem diagonalize (f : E × Bool ≃ V × Slot r) (s t : ℝ) (hs : 0 < s) :
    Z f localProb (kernel (cosh s * exp t) (sinh s) (cosh s * exp (-t))) =
      Z f localProb (D (arcosh (cosh s * cosh t))) := by
  let w := arcosh (cosh s * cosh t)
  let d := cosh s * sinh t
  have hc : 1 < cosh s * cosh t :=
    one_lt_mul_of_lt_of_le (one_lt_cosh.mpr hs.ne') (one_le_cosh _)
  have hl : 0 < sinh w := sinh_pos_iff.mpr (arcosh_pos hc)
  have hw : cosh w = cosh s * cosh t := cosh_arcosh hc.le
  have e : sinh w ^ 2 = d ^ 2 + sinh s ^ 2 := by
    have h := cosh_sq_sub_sinh_sq w
    rw [hw] at h
    unfold d
    linear_combination - h + (cosh s)^2 * (cosh_sq_sub_sinh_sq t) + cosh_sq_sub_sinh_sq s
  obtain ⟨a,b,h,hd,hp⟩ := rotate _ _ _ (sinh_pos_iff.mpr hs) hl e
  have he : kernel (cosh s * exp t) (sinh s) (cosh s * exp (-t)) =
      kernel (cosh w + d) (sinh s) (cosh w - d) := by
    rw [hw]
    unfold d
    have u : cosh s * exp t = cosh s * cosh t + cosh s * sinh t := by
      rw [cosh_eq t,sinh_eq t]; ring
    have v : cosh s * exp (-t) = cosh s * cosh t - cosh s * sinh t := by
      rw [cosh_eq t,sinh_eq t]; ring
    rw [u,v]
  rw [he,← mat a b d _ w h hd hp,← push,fix a b h]

theorem both (f : E × Bool ≃ V × Slot r) (s : ℝ) :
    Z f localProb (B s) = Z f localProb (D s) := by
  have e : sandwich H (D s) = B s := by
    simpa [D,B] using basis s 0
  have h : act (localProb (r := r)) H = localProb :=
    orthogonal _ _ (fun x y => (H_quad x y).1)
  rw [← e,← push,h]



end PortField
end
