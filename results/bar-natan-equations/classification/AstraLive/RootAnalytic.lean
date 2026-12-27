import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter
open scoped Topology

namespace BarNatan

private abbrev Space := (ℝ × ℝ) × ℝ

/-- A nonsingular analytic map of the product has a local analytic right inverse. -/
private lemma inverse_exists (F : Space → Space) (x : Space) (ha : AnalyticAt ℝ F x)
    (hinj : Function.Injective (fderiv ℝ F x)) :
    ∃ I : Space → Space, AnalyticAt ℝ I (F x) ∧ ∀ᶠ y in 𝓝 (F x), F (I y) = y := by
  let L := (fderiv ℝ F x).toLinearMap
  have hbij : Function.Bijective L :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := L)).mp hinj⟩
  let i : Space ≃L[ℝ] Space := (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt F i.toContinuousLinearMap x := ha.hasStrictFDerivAt
  let O : OpenPartialHomeomorph Space Space := hd.toOpenPartialHomeomorph _
  have hx : x ∈ O.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨O.symm, ?_, hd.eventually_right_inverse⟩
  obtain ⟨p, hp⟩ := ha
  have he : (continuousMultilinearCurryFin1 ℝ Space Space) (p 1) = i.toContinuousLinearMap :=
    hp.hasFDerivAt.unique hd.hasFDerivAt
  refine (O.hasFPowerSeriesAt_symm hx hp (i := i) ?_).analyticAt
  rw [← he]
  simp

/-- In the vertical direction the bottom entry of the differential is multiplication by d. -/
private lemma injective_at_root (G : Space → ℝ) (v : ℝ × ℝ) (z d : ℝ)
    (ha : AnalyticAt ℝ G (v, z)) (hpos : 0 < d)
    (hd : HasDerivAt (fun t => G (v, t)) d z) :
    Function.Injective (fderiv ℝ (fun x : Space => (x.1, G x)) (v, z)) := by
  let A := fderiv ℝ G (v, z)
  have hl : HasDerivAt (fun t : ℝ => (v, t)) (0, 1) z :=
    (hasDerivAt_const z v).prodMk (hasDerivAt_id' z)
  have hA : HasFDerivAt G A (v, z) := ha.differentiableAt.hasFDerivAt
  have hd' : A (0, 1) = d := (hA.comp_hasDerivAt z hl).unique hd
  have hlin (w : ℝ) : A (0, w) = w * d := by
    calc
      A (0, w) = A (w • ((0 : ℝ × ℝ), (1 : ℝ))) := by simp
      _ = w * d := by rw [map_smul, hd']; rfl
  have hF : HasFDerivAt (fun x : Space => (x.1, G x))
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod A) (v, z) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt.prodMk hA
  rw [hF.fderiv]
  intro x y h
  have hx : x.1 = y.1 := by
    have hfst := congrArg Prod.fst h
    exact hfst
  have he : A x = A y := congrArg Prod.snd h
  have hz : A (0, x.2 - y.2) = 0 := by
    rw [show (0, x.2 - y.2) = x - y from Prod.ext (by simp [hx]) rfl,
      map_sub, he, sub_self]
  rw [hlin] at hz
  exact Prod.ext hx (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hpos.ne'))

theorem root_analytic (G : (ℝ × ℝ) × ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (ha : ∀ p, AnalyticAt ℝ G p) (hr : ∀ v z, G (v,z) = 0 ↔ z = g v)
    (hd : ∀ v, ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun z => G (v,z)) d (g v)) :
    ∀ p, AnalyticAt ℝ g p := by
  intro p
  let F : Space → Space := fun x => (x.1, G x)
  have hF : AnalyticAt ℝ F (p, g p) := analyticAt_fst.prod (ha _)
  obtain ⟨d, hpos, hd'⟩ := hd p
  obtain ⟨I, hI, hright⟩ := inverse_exists F _ hF
    (injective_at_root G p (g p) d (ha _) hpos hd')
  have hzero : F (p, g p) = (p, 0) := Prod.ext rfl ((hr _ _).mpr rfl)
  rw [hzero] at hI hright
  let ins : ℝ × ℝ → Space := fun v => (v, 0)
  have hE : AnalyticAt ℝ ins p := analyticAt_id.prod analyticAt_const
  have heq : ∀ᶠ t in 𝓝 p, F (I (t, 0)) = (t, 0) :=
    hE.continuousAt.tendsto.eventually hright
  have hcomp : AnalyticAt ℝ (I ∘ ins) p := hI.comp (f := ins) hE
  apply (analyticAt_snd.comp hcomp).congr
  filter_upwards [heq] with t ht
  let i := I (t, 0)
  have h1 : i.1 = t := congrArg Prod.fst ht
  have h2 : G (i.1, i.2) = 0 := congrArg Prod.snd ht
  exact ((hr i.1 i.2).mp h2).trans (congrArg g h1)

end BarNatan
