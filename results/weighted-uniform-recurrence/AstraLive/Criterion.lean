import AstraLive.Magnitude
import AstraLive.Rotation
import AstraLive.Phase
import AstraLive.Remove

namespace URec.Ratio

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

open URec.Annulus

theorem recurrent_norm (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0) (hu : Recurs T x) :
    ∀ s ∈ factors T x, ‖s‖ = 1 :=
  unit_norm T x hx isCompact_singleton (by simp) (from_one T x hu)

theorem necessary (w : ℕ → ℂ) (c : ℂ) (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1) / w n) atTop (𝓝 c))
    (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0) (h : WRec w T x) :
    c ≠ 0 ∧ Tendsto (fun n => ‖w n‖ / ‖c‖^n) atTop (𝓝 1) := by
  have hn := not_zero w c hw hc T x hx h
  have hs := transfer w c hw hc T x h
  have ht := normalized (c • T) x hx hs (recurrent_norm _ _ hx hs) (slow hw hc hn)
    ((rescale w c hn T x).mpr h)
  exact ⟨hn,by simpa only [adjusted,norm_div,norm_pow] using ht⟩

theorem witness (w : ℕ → ℂ) (c : ℂ) (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1) / w n) atTop (𝓝 c))
    (hn : c ≠ 0) (ht : Tendsto (fun n => ‖w n‖ / ‖c‖^n) atTop (𝓝 1)) :
    ∃ T : ℂ →L[ℂ] ℂ, WRec w T 1 ∧ (‖c‖ ≠ 1 → ¬ Recurs T 1) := by
  obtain ⟨ζ,hζ,hd⟩ := rotation
  let I := ContinuousLinearMap.id ℂ ℂ
  let T := (ζ / c) • I
  refine ⟨T,?_,?_⟩
  · apply (rescale w c hn T 1).mp
    have he : c • T = ζ • I := by
      unfold T
      rw [smul_smul,mul_div_cancel₀ _ hn]
    rw [he]
    intro U hu
    have eq (n : ℕ) : (⇑(ζ • I))^[n] 1 = ζ^n := by
      rw [scaled]
      change ζ^n • (id^[n] (1:ℂ)) = _
      simp
    have hm : Tendsto (fun n => ‖adjusted w c n‖) atTop (𝓝 1) := by
      simpa only [adjusted,norm_div,norm_pow] using ht
    simpa only [eq,smul_eq_mul] using phase (slow hw hc hn) hm ζ hζ hd U hu
  intro bad recT
  have he : ζ / c ∈ factors T (1:ℂ) := by
    change (ζ/c) • (1:ℂ) ∈ closure (orbit T 1)
    exact inside T 1 1
  have h1 := recurrent_norm T 1 one_ne_zero recT _ he
  apply bad
  simpa [norm_div,hζ] using h1

theorem classification (w : ℕ → ℂ) (c : ℂ) (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1) / w n) atTop (𝓝 c)) :
    (¬ ∀ (Y : Type) [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y]
      [Module ℂ Y] [ContinuousSMul ℂ Y] [T2Space Y],
      ∀ (T : Y →L[ℂ] Y) (x : Y), WRec w T x → Recurs T x) ↔
    c ≠ 0 ∧ ‖c‖ ≠ 1 ∧ Tendsto (fun n => ‖w n‖ / ‖c‖^n) atTop (𝓝 1) := by
  constructor
  · intro bad
    by_contra fail
    apply bad
    intro Y _ _ _ _ _ _ T x h
    by_cases hx : x = 0
    · subst x
      exact zero_returns T
    obtain ⟨hn,ht⟩ := necessary w c hw hc T x hx h
    have hu : ‖c‖ = 1 := by
      by_contra hn'
      exact fail ⟨hn,hn',ht⟩
    exact Annulus.remove T x hx (isCompact_sphere (0:ℂ) 1) (by simp)
      (shifted c hu T x (transfer w c hw hc T x h))
  rintro ⟨hn,hu,ht⟩ hall
  obtain ⟨T,hT,hbad⟩ := witness w c hw hc hn ht
  exact hbad hu (hall ℂ T 1 hT)

end URec.Ratio
