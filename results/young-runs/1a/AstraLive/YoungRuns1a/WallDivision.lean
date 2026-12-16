import AstraLive.YoungRuns1a.Tilted
import AstraLive.SmoothAlternant

namespace YoungRuns1a
open Filter YoungRuns
open scoped ContDiff Topology
noncomputable section

def onWall (q : Local) := Collision (X q.2) (Y q.2) (Z q.2)
def vand (θ : Angle) := wallProduct θ.1 θ.2

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- Division in the entire vector space retains one quotient on
a common open neighborhood. Slopes are unchanged by using turns. -/
theorem divide_walls {f : Local → V} (h : SmoothNear f)
    (hz : ∀ᶠ q in 𝓝 (0:Local), onWall q → f q = 0) :
    ∃ g : Local → V, ContDiff ℝ ∞ g ∧ ∀ᶠ q in 𝓝 0, f q = vand q.2 • g q := by
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp (h.and hz)
  have hr : 0 < ε/3 := by positivity
  let F (q : Local) := (localGate (ε/3) q : ℂ) • f q
  have hF : ContDiff ℝ ∞ F :=
    smooth_gate hr fun q hq => (hb (by rw [dist_zero_right]; linarith)).1
  have h₀ (q : Local) (hq : onWall q) : F q = 0 := by
    rcases lt_or_ge ‖q‖ (2*(ε/3)) with hp | hp
    · have he : f q = 0 := (hb (by rw [dist_zero_right]; linarith)).2 hq
      simp [F,he]
    · simp [F,gate_outer hr hp]
  have hw : WallZeros F :=
    ⟨hF,fun _ x => h₀ _ (wall_first x),fun _ x => h₀ _ (wall_second x),
      fun _ x => h₀ _ (wall_third x)⟩
  refine ⟨quotientWalls F,hw.smooth_quotient,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:Local) hr] with q hq
  rw [Metric.mem_ball,dist_zero_right] at hq
  have he := hw.factor q.1 q.2.1 q.2.2
  change F q = vand q.2 • quotientWalls F q at he
  rw [← he]
  simp [F,gate_inner hr hq]

theorem residue_quotient :
    ∃ g : Local → Lattice, ContDiff ℝ ∞ g ∧
      ∀ᶠ q in 𝓝 0, Lifted 0 (tilt (residue q)) (vand q.2 • g q) := by
  obtain ⟨F,hF,h⟩ := smooth_tilted 0
  have hz : ∀ᶠ q in 𝓝 (0:Local), onWall q → F q = 0 := by
    filter_upwards [h] with q hq
    exact fun hw => hq.zero (tilted_collision q hw)
  obtain ⟨g,hg,he⟩ := divide_walls hF hz
  exact ⟨g,hg,(h.and he).mono fun _ hq => hq.2 ▸ hq.1⟩

theorem vand_bound (θ : Angle) : |vand θ| ≤ 12 * ‖θ‖^3 := by
  have h₁ : |θ.1| ≤ ‖θ‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
  have h₂ : |θ.2| ≤ ‖θ‖ := by
    rw [Prod.norm_def]
    exact (Real.norm_eq_abs _).symm.le.trans (le_max_right _ _)
  have ha : |θ.2-θ.1| ≤ 2*‖θ‖ := (abs_sub _ _).trans (by linarith)
  have hb : |θ.2+2*θ.1| ≤ 3*‖θ‖ := (abs_add_le _ _).trans (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  have hc : |θ.2+θ.1/2| ≤ 2*‖θ‖ := (abs_add_le _ _).trans (by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith [norm_nonneg θ])
  rw [vand, wallProduct, abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (by positivity))
    hc (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end
end YoungRuns1a
