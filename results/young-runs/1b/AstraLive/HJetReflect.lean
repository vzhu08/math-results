import AstraLive.HJetTracks
import AstraLive.OddWaveAngles

noncomputable section
namespace YoungRuns.HJet.Match
open Cubic Filter Topology

theorem one : Match (num 1) (fun _ => 1) 1 := by simpa using number 1

theorem three_inputs :
    Match plus (fun z => 1+z) 1 ∧ Match minus (fun z => (1+z)⁻¹) 1 := by
  have h : Match plus (fun z => 1+z) 1 := by simpa using! one.add input
  exact ⟨h,by simpa using! h.inv one_ne_zero⟩

theorem parameter : Match t (fun _ => criticalH) criticalH := by
  simpa [criticalH] using! const (HExact.r2 - 1)

variable {x y : HJet} {u v : ℂ → ℂ} {a : ℂ}

theorem denominator (h : Match x u a) :
    Match (den x) (fun z => oddRunDen (criticalH*u z)) (oddRunDen (criticalH*a)) :=
  let hx := parameter.mul h
  (one.add hx).sub (hx.mul hx)

theorem hEnergy (hx : Match x u 1) (hy : Match y v 1) :
    Match (energy x y) (fun z => pairEnergy criticalH (u z) (v z))
      (pairEnergy criticalH 1 1) :=
  ((parameter.mul hx).div hx.denominator den_center).add
    ((parameter.mul hy).div hy.denominator den_center)

theorem hReflected (hx : Match x u 1) (hy : Match y v 1) :
    Match (reflected x y) (fun z => reflectedSum criticalH (u z) (v z))
      (reflectedSum criticalH 1 1) := by
  have e := hx.hEnergy hy
  have h := (((one.sub e).mul (((hx.mul hy).mul (parameter.mul parameter)).sub one)).div
    (e.mul parameter) (mul_ne_zero (by norm_num [pairEnergy_center]) criticalH_ne))
  simpa only [reflectedSum, sq] using! (h.sub hx).sub hy

theorem hDisc (hx : Match x u 1) (hy : Match y v 1) :
    Match (disc x y) (fun z => rootDisc criticalH (u z) (v z)) 5 := by
  have h := hx.hReflected hy
  rw [← rootDisc_center]
  have hc : Match (num 4) (fun _ => 4) 4 := by simpa using number 4
  simpa only [rootDisc,sq] using! (h.mul h).sub ((hc.mul hx).mul hy)

theorem sqrt_five : Complex.sqrt 5 = HExact.r5.val := by
  rw [HExact.val_r5, Complex.sqrt_eq_real_add_ite]
  have he : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]
  norm_num

theorem hRadical (hx : Match x u 1) (hy : Match y v 1) :
    Match (radical x y) (fun z => Complex.sqrt (rootDisc criticalH (u z) (v z)))
      (Complex.sqrt (rootDisc criticalH 1 1)) := by
  let d (z : ℂ) := rootDisc criticalH (u z) (v z)
  have hd := hx.hDisc hy
  have he : d 0 = 5 := hd.at_zero
  have hc : ContinuousAt (fun z => Complex.sqrt (d z)) 0 := by
    have hh : ContinuousAt Complex.sqrt (d 0) := by
      rw [he]
      exact Complex.continuousAt_sqrt (Or.inl (by norm_num))
    exact hh.comp hd.trace.cont
  have hs : Complex.sqrt (d 0) = HExact.r5.val := by rw [he,sqrt_five]
  constructor
  · rw [radical, eval_root]
    apply hd.trace.root hc hs
    · rw [HExact.val_r5, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
      positivity
    · exact Eventually.of_forall fun z => by
        change Complex.sqrt (d z) * Complex.sqrt (d z) = d z
        rw [← sq, Complex.sqrt, ← Complex.cpow_mul_nat]
        norm_num
  · rw [hx.at_zero,hy.at_zero]

theorem hRoots (hx : Match x u 1) (hy : Match y v 1) :
    Match (inner x y) (fun z => innerRoot criticalH (u z) (v z)) (innerRoot criticalH 1 1) ∧
    Match (outer x y) (fun z => outerRoot criticalH (u z) (v z)) (outerRoot criticalH 1 1) := by
  have h : Match (num (1/2)) (fun _ => (2:ℂ)⁻¹) (2:ℂ)⁻¹ := by
    simpa [one_div] using number (1/2)
  have hs := hx.hReflected hy
  have hd := hx.hRadical hy
  simp only [innerRoot,outerRoot,div_eq_mul_inv]
  exact ⟨(hs.add hd).mul h, (hs.sub hd).mul h⟩

end YoungRuns.HJet.Match
