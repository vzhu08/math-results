import AstraLive.Bes
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Real Set Filter
open scoped Interval Topology
namespace PortField


private theorem adapted (K S : ℝ) (f f₁ f₂ g g₁ g₂ : ℝ → ℝ)
    (df : ∀ x, HasDerivAt f (f₁ x) x) (ddf : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (dg : ∀ x, HasDerivAt g (g₁ x) x) (ddg : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (gp : ∀ x ≥ 0, 0 < g x)
    (sub : ∀ x, 0 < x → x ≤ S → f₁ x + x * f₂ x ≤ K^2 * x * f x)
    (sol : ∀ x > 0, g₁ x + x * g₂ x = K^2 * x * g x) :
    AntitoneOn (fun x => f x / g x) (Icc 0 S) := by
  let W : ℝ → ℝ := fun x => x * (f₁ x * g x - f x * g₁ x)
  let V : ℝ → ℝ := fun x =>
    (f₁ x + x * f₂ x) * g x - (g₁ x + x * g₂ x) * f x
  have dW (x : ℝ) : HasDerivAt W (V x) x := by
    have h := (hasDerivAt_id' x).fun_mul
      (((ddf x).fun_mul (dg x)).fun_sub ((df x).fun_mul (ddg x)))
    have heq : V x = 1 * (f₁ x * g x - f x * g₁ x) +
        x * (f₂ x * g x + f₁ x * g₁ x - (f₁ x * g₁ x + f x * g₂ x)) := by
      dsimp [V]
      ring
    rw [heq]
    exact h
  have anti : AntitoneOn W (Icc 0 S) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := V) (convex_Icc 0 S)
    · intro x _
      exact (dW x).continuousAt.continuousWithinAt
    · exact fun x _ => (dW x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc, mem_Ioo] at hx
      dsimp [V]
      rw [sol x hx.1]
      linarith only [mul_le_mul_of_nonneg_right (sub x hx.1 hx.2.le) (gp x hx.1.le).le]
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x => (f₁ x * g x - f x * g₁ x) / (g x)^2) (convex_Icc 0 S)
  · intro x hx
    exact ((df x).fun_div (dg x) (gp x hx.1).ne').continuousAt.continuousWithinAt
  · intro x hx
    exact ((df x).fun_div (dg x)
      (gp x (interior_subset hx).1).ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have h := anti (show (0:ℝ) ∈ Icc 0 S from ⟨le_rfl,hx.1.le.trans hx.2.le⟩)
      (show x ∈ Icc 0 S from ⟨hx.1.le,hx.2.le⟩) hx.1.le
    have hn : f₁ x * g x - f x * g₁ x ≤ 0 := by
      by_contra! hpos
      have hd := mul_pos hx.1 hpos
      simp only [W, zero_mul] at h
      exact hd.not_ge h
    exact div_nonpos_of_nonpos_of_nonneg hn (sq_nonneg _)


theorem compare (f f₁ f₂ : ℝ → ℝ) (K S : ℝ) (hs : 0 ≤ S)
    (df : ∀ x, HasDerivAt f (f₁ x) x) (ddf : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (sub : ∀ x, 0 < x → x ≤ S → f₁ x + x * f₂ x ≤ K^2 * x * f x) :
    π * f S ≤ f 0 * angle 0 (K*S) := by
  let g := fun x => angle 0 (K*x)
  let u := fun x => K * angle 1 (K*x)
  let v := fun x => K * (K * angle 2 (K*x))
  have h (k : ℕ) (x : ℝ) :
      HasDerivAt (fun y => angle k (K*y)) (K*angle (k+1) (K*x)) x := by
    have a := (angle_deriv k (K*x)).comp x ((hasDerivAt_id' x).const_mul K)
    rw [mul_one,mul_comm (angle (k+1) (K*x))] at a
    exact a
  have sol (x : ℝ) (_ : 0 < x) : u x + x*v x = K^2*x*g x := by
    unfold u v g
    linear_combination K * angle_eq (K*x)
  have anti := adapted K S f f₁ f₂ g u v df ddf (h 0)
    (fun x => (h 1 x).const_mul K) (fun _ _ => angle_pos _) sub sol
  have a := anti (show (0:ℝ) ∈ Icc 0 S from ⟨le_rfl,hs⟩)
    (show S ∈ Icc 0 S from ⟨hs,le_rfl⟩) hs
  simp only [g,mul_zero,angle_zero] at a
  rw [mul_comm]
  exact (div_le_div_iff₀ (angle_pos _) pi_pos).mp a

end PortField
end
