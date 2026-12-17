import AstraLive.Transport

namespace URec.Ratio

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

open URec.Annulus

noncomputable def adjusted (w : ℕ → ℂ) (c : ℂ) (n : ℕ) := w n / c^n

theorem slow {w : ℕ → ℂ} {c : ℂ} (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1)/w n) atTop (𝓝 c)) (hn : c ≠ 0) :
    Lag (adjusted w c) 1 := by
  apply lags
  · exact hw.mono (fun _ h => div_ne_zero h (pow_ne_zero _ hn))
  have h := hc.div_const c
  rw [div_self hn] at h
  apply h.congr'
  filter_upwards [hw] with n he
  unfold adjusted
  rw [pow_succ]
  field_simp

theorem rescale (w : ℕ → ℂ) (c : ℂ) (hn : c ≠ 0) (T : X →L[ℂ] X) (x : X) :
    WRec (adjusted w c) (c • T) x ↔ WRec w T x := by
  have he (n : ℕ) : adjusted w c n • (⇑(c • T))^[n] x = w n • T^[n] x := by
    rw [scaled,smul_smul,adjusted,div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  simp only [WRec,he]

theorem not_zero (w : ℕ → ℂ) (c : ℂ) (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1)/w n) atTop (𝓝 c))
    (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0) (h : WRec w T x) : c ≠ 0 := by
  intro e
  subst c
  obtain ⟨g,hg⟩ := transfer w 0 hw hc T x h _ (compl_singleton_mem_nhds hx)
  obtain ⟨i,hi⟩ := hg 1
  change (⇑((0:ℂ) • T))^[1+i.val] x ≠ 0 at hi
  rw [scaled,zero_pow (by omega : 1+i.val ≠ 0),zero_smul] at hi
  exact hi rfl

theorem constant_norm (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0)
    (h : ∀ s ∈ factors T x, ‖s‖ = 1) (b : ℂ)
    (hb : WRec (fun _ => b) T x) : ‖b‖ = 1 := by
  have bn : b ≠ 0 := by
    obtain ⟨g,hg⟩ := hb _ (compl_singleton_mem_nhds hx)
    obtain ⟨i,hi⟩ := hg 0
    intro he
    exact hi (by rw [he,zero_smul]; rfl)
  have hm : b⁻¹ ∈ factors T x := by
    apply mem_closure_iff_nhds.mpr
    intro U hu
    have hw : (fun y : X => b⁻¹ • y) ⁻¹' U ∈ 𝓝 x :=
      (show Continuous (fun y : X => b⁻¹ • y) by fun_prop).continuousAt.preimage_mem_nhds hu
    obtain ⟨g,hg⟩ := hb _ hw
    obtain ⟨i,hi⟩ := hg 0
    change b⁻¹ • b • T^[0+i.val] x ∈ U at hi
    rw [inv_smul_smul₀ bn] at hi
    exact ⟨_,hi,0+i.val,rfl⟩
  simpa using h _ hm

end URec.Ratio
