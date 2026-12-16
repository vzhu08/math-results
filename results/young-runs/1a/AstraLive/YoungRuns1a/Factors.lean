import AstraLive.YoungRuns1a.RegularWaves

namespace YoungRuns1a
open Set Filter YoungRuns
open scoped Topology ContDiff
noncomputable section

theorem uniform_division {ι : Type} (f : ι → Local → ℂ)
    (h : ∀ᶠ q in 𝓝 (0:Local), ∀ i, ContDiffAt ℝ ∞ (f i) q)
    (hz : ∀ i q, onWall q → f i q = 0) :
    ∃ A : ι → Local → ℂ, (∀ i, ContDiff ℝ ∞ (A i)) ∧
      ∀ᶠ q in 𝓝 (0:Local), ∀ i, f i q = (vand q.2 : ℂ) * A i q := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp h
  have hr : 0 < ε/3 := by positivity
  let F (i : ι) (q : Local) := (localGate (ε/3) q : ℂ) • f i q
  have hF (i : ι) : ContDiff ℝ ∞ (F i) :=
    smooth_gate hr fun q hq => hb (by rw [dist_zero_right]; linarith) i
  have h₀ (i : ι) (q : Local) (hq : onWall q) : F i q = 0 := by simp [F,hz i q hq]
  have hw (i : ι) : WallZeros (F i) :=
    ⟨hF i,fun _ x => h₀ i _ (wall_first x),fun _ x => h₀ i _ (wall_second x),
      fun _ x => h₀ i _ (wall_third x)⟩
  refine ⟨fun i => quotientWalls (F i),fun i => (hw i).smooth_quotient,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:Local) hr] with q hq
  intro i
  rw [Metric.mem_ball,dist_zero_right] at hq
  have he := (hw i).factor q.1 q.2.1 q.2.2
  change F i q = vand q.2 • quotientWalls (F i) q at he
  rw [← smul_eq_mul,Complex.coe_smul,← he]
  simp [F,gate_inner hr hq]

structure Factors (a : ℝ) where
  left : rapidSpace → Local → ℂ
  right : rapidSpace → Local → ℂ
  tail : Local → Lattice
  sl : ∀ x, ContDiff ℝ ∞ (left x)
  sr : ∀ x, ContDiff ℝ ∞ (right x)
  st : ContDiff ℝ ∞ tail
  hl : ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ, ‖θ‖ ≤ 2*a → ∀ x : rapidSpace,
    leftWave x.val (s,θ) = (vand θ : ℂ) * left x (s,θ)
  hr : ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ, ‖θ‖ ≤ 2*a → ∀ y : rapidSpace,
    signal y.val θ = (vand θ : ℂ) * right y (s,θ)
  ht : ∀ s : ℝ, ‖s‖ ≤ a → ∀ θ, ‖θ‖ ≤ 2*a →
    Lifted 0 (tilt (residue (s,θ))) (vand θ • tail (s,θ))

theorem factors_small : ∀ᶠ a in 𝓝[>] (0:ℝ), Nonempty (Factors a) := by
  obtain ⟨A,ha,hA⟩ := uniform_division (fun x : rapidSpace => leftWave x.val)
    smooth_left (fun x => left_wall x.val)
  obtain ⟨B,hb,hB⟩ := uniform_division (fun (y : rapidSpace) (q : Local) => signal y.val q.2)
    smooth_signal (fun y => signal_wall y.val)
  obtain ⟨T,ht,hT⟩ := residue_quotient
  filter_upwards [local_box hA,local_box hB,local_box hT] with a hu hv hw
  exact ⟨A,B,T,ha,hb,ht,hu,hv,hw⟩

end
end YoungRuns1a
