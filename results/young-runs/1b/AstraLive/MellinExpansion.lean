import AstraLive.SmoothDivision
import AstraLive.MellinBoundary
import AstraLive.SingleRecursion

/-! Repeated subtraction of the two boundary values gives the expansion
to every order without differentiating a singular integral. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

structure MellinState (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  f : ℝ × ℝ → E
  regular : ℝ → E
  smooth : ContDiff ℝ ∞ f
  smoothReg : ContDiff ℝ ∞ regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

namespace MellinState

variable (D : MellinState E)

def value (s : ℝ) := D.regular s + mellin D.f s

def axes (s : ℝ) := D.regular s + fromParam (fun x => divAxis D.f (x,0)) s +
    fromParam (fun y => divSecond D.f (0,y)) s

theorem smooth_axes : ContDiff ℝ ∞ D.axes :=
  (D.smoothReg.add (smooth_fromParam ((smooth_divAxis D.smooth).comp
    (contDiff_id.prodMk contDiff_const)))).add
    (smooth_fromParam ((smooth_divSecond D.smooth).comp (contDiff_const.prodMk contDiff_id)))

def advance : MellinState E where
  f := divSecond (divAxis D.f)
  regular := smoothQuot D.axes
  smooth := smooth_divSecond (smooth_divAxis D.smooth)
  smoothReg := smooth_smoothQuot D.smooth_axes

theorem step (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.value s = D.axes 0 + Real.log s • (-D.f (0,0)) + s • D.advance.value s := by
  have hm := mellin_step (smooth_divSecond (smooth_divAxis D.smooth)).continuous
    ((smooth_divAxis D.smooth).continuous.comp (continuous_id.prodMk continuous_const))
    ((smooth_divSecond D.smooth).continuous.comp (continuous_const.prodMk continuous_id))
    (mixed_spec D.smooth) hs.1 hs.2.le
  change D.regular s + mellin D.f s = D.axes 0 + Real.log s • (-D.f (0,0)) +
    s • (smoothQuot D.axes s + mellin (divSecond (divAxis D.f)) s)
  rw [hm, smul_add, ← add_assoc (D.axes 0 + _), add_right_comm (D.axes 0), ← smoothQuot_spec D.smooth_axes s]
  simp only [axes, fromParam, Function.comp_apply, id_eq, neg_smul, smul_neg]
  abel

omit [CompleteSpace E] in
theorem small : Tendsto (fun s : ℝ => s • D.value s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr := (tendsto_nhdsWithin_of_tendsto_nhds (D.smoothReg.continuous.tendsto 0)
    (s := Ioi (0 : ℝ)))
  have hz := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := 0))).smul hr
  simpa only [value, smul_add, zero_smul, zero_add, id_eq] using
    hz.add (mellin_small D.smooth.continuous)

def coeff (n : ℕ) := (advance^[n] D).axes 0

def logCoeff (n : ℕ) := -(advance^[n] D).f (0,0)

theorem expansion : SingleExpansion D.value D.coeff D.logCoeff := by
  apply singleExpansion_rec (f := fun n => (advance^[n] D).value)
  · intro n s hs
    rw [Function.iterate_succ_apply']
    exact (advance^[n] D).step s hs
  · intro n
    exact (advance^[n] D).small

end MellinState

theorem mellin_expansion {f : ℝ × ℝ → E} {g : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    ∃ a b, SingleExpansion (fun s => g s + mellin f s) a b ∧ b 0 = -f (0,0) := by
  let D : MellinState E := ⟨f,g,hf,hg⟩
  exact ⟨D.coeff, D.logCoeff, D.expansion, rfl⟩

end YoungRuns
