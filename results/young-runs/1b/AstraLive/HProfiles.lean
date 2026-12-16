import AstraLive.HFourierBase

/- H specialization of Profiles. -/
namespace YoungRuns1b
open YoungRuns1a
noncomputable section

def cyclic : Order3 → ℂ
  | .xyz | .yzx | .zxy => 1
  | _ => 0

def amp (r : Order3) (j : Fin 3) (t x y z : ℂ) : ℂ :=
  waveScale t * (x⁻¹*z) *
    (if j = 0 then sign3 r * ordinary t x y z
     else if j = 1 then cyclic r * amplitudeI t x y z
     else cyclic r * amplitudeJ t x y z)

def ratio (j : Fin 3) (t x y z : ℂ) : ℂ :=
  if j = 0 then 0 else if j = 1 then innerRoot t x y * x⁻¹ else (outerRoot t y z)⁻¹ * z

def waveAmp (t : ℂ) (i : Band) (θ : Angle) :=
  amp i.1 i.2 t (turn i.1 0 θ) (turn i.1 1 θ) (turn i.1 2 θ)

def waveRatio (t : ℂ) (i : Band) (θ : Angle) :=
  ratio i.2 t (turn i.1 0 θ) (turn i.1 1 θ) (turn i.1 2 θ)

def baseAmp (i : Band) := if i.2 = 0 then sign3 i.1 else (0 : ℂ)

def rawProfile (t : ℂ) : Profile := fun i n θ => waveAmp t i θ * waveRatio t i θ ^ n

def waveColumns (t : ℂ) : Columns := fun p θ => wave t (X θ) (Y θ) (Z θ) p.1 p.2

def wallPacket (r : Order3) (t x y z : ℂ) (p : Cell) :=
  sign3 r * ordinary t x y z * plane x z p.1 p.2 +
  cyclic r * amplitudeI t x y z * plane (innerRoot t x y) z p.1 p.2 +
  cyclic r * amplitudeJ t x y z * plane x (outerRoot t y z) p.1 p.2

private theorem mode_remove {x z : ℂ} (hx : x ≠ 0) (hz : z ≠ 0) (a b : ℂ) (p : Cell) :
    (x⁻¹*z) * ((a*x⁻¹)^p.1 * (b*z)^p.2) * (x^(p.1+1) * z⁻¹^(p.2+1)) =
      a^p.1 * b^p.2 := by
  rw [pow_succ, pow_succ, mul_pow, mul_pow, inv_pow, inv_pow]
  field_simp

private theorem band_triple (r : Order3) (t : ℂ) (p : Cell) (θ : Angle) :
    (∑ j : Fin 3, slice (bandFreq r) (depth j) (rawProfile t (r,j)) p θ) =
      waveScale t * wallPacket r t (turn r 0 θ) (turn r 1 θ) (turn r 2 θ) p := by
  let x := turn r 0 θ
  let y := turn r 1 θ
  let z := turn r 2 θ
  have hm := mode_remove (show x ≠ 0 from turn_ne _ _ _) (show z ≠ 0 from turn_ne _ _ _)
  have h₀ := hm x z⁻¹ p
  have h₁ := hm (innerRoot t x y) z⁻¹ p
  have h₂ := hm x (outerRoot t y z)⁻¹ p
  simp only [x,y,z, mul_inv_cancel₀ (turn_ne _ _ _), inv_mul_cancel₀ (turn_ne _ _ _),
    one_pow, one_mul, mul_one] at h₀ h₁ h₂
  simp [Fin.sum_univ_three, slice, rawProfile, waveAmp, waveRatio, amp, ratio, depth,
    strict_mode, wallPacket, plane]
  linear_combination
    waveScale t * sign3 r * ordinary t x y z * h₀ +
    waveScale t * cyclic r * amplitudeI t x y z * h₁ +
    waveScale t * cyclic r * amplitudeJ t x y z * h₂

theorem bands_wave (t : ℂ) : bands (rawProfile t) = waveColumns t := by
  funext p θ
  rw [bands, Fintype.sum_prod_type]
  simp only [band_triple, ← Finset.mul_sum, sum_order3]
  change waveScale t * (wallPacket .xyz t (X θ) (Y θ) (Z θ) p +
    (wallPacket .yzx t (Y θ) (Z θ) (X θ) p +
    (wallPacket .zxy t (Z θ) (X θ) (Y θ) p +
    (wallPacket .yxz t (Y θ) (X θ) (Z θ) p +
    (wallPacket .xzy t (X θ) (Z θ) (Y θ) p +
      wallPacket .zyx t (Z θ) (Y θ) (X θ) p))))) = _
  simp only [wallPacket, sign3, cyclic, waveColumns, wave, packet,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

end
end YoungRuns1b
