import AstraLive.HThrough

/- H specialization of PositiveWave. -/
namespace YoungRuns1b
open YoungRuns1a
open Filter MeasureTheory
open scoped Topology Classical
noncomputable section

variable {a s : ℝ}

theorem localWave_uniform (h : Admissible a s) (p : Cell) (θ : Angle) :
    ‖localWave a s p θ‖ ≤ 36 := by
  rw [← bands_cut,bands]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (2:ℝ)) ?_).trans ?_)
  · intro i _
    rw [slice,norm_mul,mode_norm,mul_one]
    exact (profiles_decay h.1 h.2 i _ θ).1.trans (mul_le_of_le_one_right
      (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num)))
  · norm_num [Band,card_order3]

structure Interior (a s : ℝ) : Prop where
  ok : Admissible a s
  pos : 0 < s
  half : s ≤ criticalH
  resp : ∀ θ, ‖θ‖ ≤ 2*a →
    Response (radialT s) (lambda s θ)
      (wave (radialT s) (X θ) (Y θ) (Z θ)) (residue (s,θ))

theorem unit_response :
    ∀ᶠ q : Local in 𝓝 0, q.1 ∈ Set.Icc (0:ℝ) criticalH →
    Response (radialT q.1) (lambda q.1 q.2)
      (wave (radialT q.1) (X q.2) (Y q.2) (Z q.2)) (residue q) := by
  filter_upwards [eventually_waves radial_center.tendsto
    (angle_center .xyz 0).tendsto (angle_center .xyz 1).tendsto
    (angle_center .xyz 2).tendsto] with q h hs
  have hb (i : Fin 3) : ‖radialT q.1 * turn .xyz i q.2‖ ≤ 1/2 := by
    rw [norm_mul,turn_norm,mul_one]
    exact radiusH_le ⟨hs.1,hs.2.trans oddCritical_half⟩
  exact h (turn_product .xyz _) (hb 0) (hb 1) (hb 2)

theorem interior_small : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), Interior a s := by
  filter_upwards [admissible_small,local_box unit_response,
    self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with a ha he hp
  filter_upwards [Ioo_mem_nhdsGT (show 0 < a from hp),
    Ioo_mem_nhdsGT criticalH_positive] with s hs ht
  have hn : ‖s‖ ≤ a := by rw [Real.norm_of_nonneg hs.1.le]; exact hs.2.le
  exact ⟨ha s hn,hs.1,ht.2.le,fun θ hθ => he s hn θ hθ ⟨hs.1.le,ht.2.le⟩⟩

def inputRatio (s : ℝ) (u : Lattice) (θ : Angle) := signal u θ / lambda s θ

theorem Interior.nonzero (h : Interior a s) (θ : Angle) : lambda s θ ≠ 0 := by
  intro he
  have ht := lambda_pos h.pos h.half θ
  rw [he,Complex.zero_re] at ht
  exact h.pos.not_ge ht

theorem Interior.ratio (h : Interior a s) {u : Lattice} (hu : Rapid u) :
    Continuous (inputRatio s u) :=
  (signal_continuous hu).div (lambda_continuous h.pos.le h.half) h.nonzero

-- Keep existence proofs out of the definition. The coordinates below
-- determine its value uniquely throughout the interior.
def positiveWave (a s : ℝ) (u : rapidSpace) : Lattice :=
  if Interior a s then
    Classical.epsilon fun v : Lattice => ∀ x : Point, v.val x =
      fill (coeffIntegral (localWave a s) (inputRatio s u.val)) x
  else 0

theorem positive_coord (h : Interior a s) (u : rapidSpace) (x : Point) :
    (positiveWave a s u).val x =
    fill (coeffIntegral (localWave a s) (inputRatio s u.val)) x := by
  have hv : ∃ v : Lattice, ∀ x : Point, v.val x =
      fill (coeffIntegral (localWave a s) (inputRatio s u.val)) x :=
    ⟨(localWave_bound h.ok.1 h.ok.2).output (by norm_num)
      (localWave_continuous h.ok.1 h.ok.2) (h.ratio u.property), fun _ => rfl⟩
  rw [positiveWave,ite_eq_left h]
  exact Classical.epsilon_spec hv x

theorem Interior.equation (h : Interior a s) (θ : Angle) (i j : ℕ) :
    fieldAction (radialT s) (fieldAt (localWave a s) θ) i j =
      lambda s θ * localWave a s (i,j) θ + (cutoff a θ : ℂ) * residue (s,θ) i j := by
  rcases le_total ‖θ‖ (2*a) with hθ|hθ
  · exact ((h.resp θ hθ).scale (cutoff a θ : ℂ)).action i j
  · simp [fieldAction,fieldAt,localWave,cutoff_outer h.ok.1 hθ]

theorem positive_product (h : Interior a s) (u : rapidSpace) (x : Point) :
    (L (radialT s) (positiveWave a s u)).val x =
      fill (coeffIntegral (correctionColumn a s) (signal u.val)) x := by
  have ht : ‖radialT s‖ ≤ 1/2 := radiusH_le ⟨h.pos.le,h.half.trans oddCritical_half⟩
  rw [through_kernel ht (localWave_continuous h.ok.1 h.ok.2) (localWave_uniform h.ok)
    (h.ratio u.property) (positive_coord h u)]
  suffices (fun p : Cell => ∫ θ, fieldAction (radialT s) (fieldAt (localWave a s) θ)
      p.1 p.2 * inputRatio s u.val θ ∂torus) =
      coeffIntegral (correctionColumn a s) (signal u.val) by rw [this]
  funext p
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  simp only [h.equation,inputRatio,correctionColumn,Pi.add_apply,residualColumns]
  field_simp [h.nonzero θ]


def candidate (a s : ℝ) (u : rapidSpace) := (scaleM a : ℂ) • u.val + positiveWave a s u

theorem candidate_product (h : Interior a s) (u : rapidSpace) (x : Point) :
    (L (radialT s) (candidate a s u)).val x =
      ((scaleM a : ℂ) • L (radialT s) u.val : Lattice).val x +
      fill (coeffIntegral (correctionColumn a s) (signal u.val)) x := by
  rw [candidate,map_add,map_smul,lp.coeFn_add,Pi.add_apply,positive_product h]

end
end YoungRuns1b
