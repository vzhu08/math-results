import AstraLive.OddWaveLimit

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
noncomputable section

def ExpBound (C : ℝ) (v : FieldQ) : Prop :=
  ∀ i j, ‖v i j‖ ≤ C * (3/4)^(i+j)

theorem ExpBound.add {C D : ℝ} {v w : FieldQ} (hv : ExpBound C v) (hw : ExpBound D w) :
    ExpBound (C+D) (v+w) := by
  intro i j
  rw [Pi.add_apply, Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hv i j) (hw i j))

theorem ExpBound.scale {C : ℝ} {v : FieldQ} (c : ℂ) (hv : ExpBound C v) :
    ExpBound (‖c‖*C) (c • v) := by
  intro i j
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv i j) (norm_nonneg _)

def wallBound (t v : ℂ) := ‖t * waveD t v‖ * (5/3 + ‖t*v‖)

theorem wall_norm (t v : ℂ) (i : ℕ) : ‖wallFactor t i v‖ ≤ wallBound t v * (5/3)^i := by
  rw [wallFactor, wallBound, norm_mul, mul_assoc ‖t * waveD t v‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [add_mul, ← pow_succ']
  exact (norm_add_le _ _).trans (add_le_add (norm_jumpCoeff _)
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_jumpCoeff _) (norm_nonneg _))))

private theorem geom_bound {x y : ℂ} (hx : ‖x‖ ≤ 3/4) (hy : ‖y‖ ≤ 9/20) (i j : ℕ)
    (t v : ℂ) :
    ‖x^i * y^j * wallFactor t j v‖ ≤ wallBound t v * (3/4)^(i+j) := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  apply (mul_le_mul_of_nonneg_left (wall_norm t v j) (by positivity)).trans
  rw [mul_mul_mul_comm, mul_comm (‖x‖^i), mul_assoc, ← mul_pow, pow_add]
  have hb : 0 ≤ wallBound t v := by unfold wallBound; positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)) hb

def remnantBound (t x y z : ℂ) :=
  ‖amplitudeI t x y z‖ * wallBound t z +
    ‖amplitudeJ t x y z‖ * wallBound t (innerRoot t y z)

def residualBound (t x y z : ℂ) :=
  ‖waveScale t‖ * (remnantBound t x y z + remnantBound t y z x + remnantBound t z x y)

def DecayingPair (t x y : ℂ) := ‖innerRoot t x y‖ ≤ 1/2 ∧ ‖(outerRoot t x y)⁻¹‖ ≤ 1/2

variable {t x y z : ℂ}

theorem remnant_bound (ht : ‖t‖ ≤ 9/20) (hxy : DecayingPair t x y)
    (hyz : DecayingPair t y z) : ExpBound (remnantBound t x y z) (remnant t x y z) := by
  apply ExpBound.add
  · apply ExpBound.scale
    exact fun i j => geom_bound (hxy.1.trans (by norm_num)) ht i j t z
  · apply ExpBound.scale
    intro i j
    unfold defectI
    rw [add_comm i j]
    have h : ‖t*(outerRoot t y z)⁻¹‖ ≤ 9/20 :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (hyz.2.trans (by norm_num))).trans ht)
    exact geom_bound (hyz.2.trans (by norm_num)) h j i t (innerRoot t y z)

theorem residual_bound (ht : ‖t‖ ≤ 9/20) (hxy : DecayingPair t x y)
    (hyz : DecayingPair t y z) (hzx : DecayingPair t z x) :
    ExpBound (residualBound t x y z) (residual t x y z) :=
  (((remnant_bound ht hxy hyz).add (remnant_bound ht hyz hzx)).add
    (remnant_bound ht hzx hxy)).scale _

end
end YoungRuns
