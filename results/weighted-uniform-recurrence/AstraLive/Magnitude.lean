import AstraLive.Clusters
import AstraLive.Adjust

namespace URec.Ratio

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

open URec.Annulus

theorem normalized (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0)
    (one : Recurs T x) (hu : ∀ s ∈ factors T x, ‖s‖ = 1)
    {r : ℕ → ℂ} (hl : Lag r 1) (hw : WRec r T x) :
    Tendsto (fun n => ‖r n‖) atTop (𝓝 1) := by
  have h := constant_norm T x hx hu
  have lag : Lag (fun _ => 1) 1 := lags (by simp) (by simp)
  have rec1 : WRec (fun _ => 1) T x := by simpa [WRec,Recurs] using one
  apply squeeze_modulus
  · simpa using quotient_clusters T x lag hl rec1 hw h
  simpa using quotient_clusters T x hl lag hw rec1 h

theorem shifted (c : ℂ) (hn : ‖c‖ = 1) (T : X →L[ℂ] X) (x : X)
    (hs : Recurs (c • T) x) : visits (Metric.sphere (0:ℂ) 1) T x := by
  intro U hu
  obtain ⟨g,hg⟩ := hs U hu
  refine ⟨g,fun m => ?_⟩
  obtain ⟨i,hi⟩ := hg m
  refine ⟨i,c^(m+i.val),by simp [Metric.mem_sphere,norm_pow,hn],?_⟩
  simpa only [scaled] using hi

theorem from_one (T : X →L[ℂ] X) (x : X) (h : Recurs T x) :
    visits {1} T x := by
  intro U hu
  simpa using h U hu

theorem zero_returns (T : X →L[ℂ] X) : Recurs T (0:X) := by
  have h (n : ℕ) : T^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
  intro U hu
  exact ⟨0,fun m => ⟨0,by simp only [h]; exact mem_of_mem_nhds hu⟩⟩

end URec.Ratio
