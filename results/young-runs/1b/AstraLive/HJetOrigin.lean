import AstraLive.HJetReflect
import AstraLive.HJetCertificate
import AstraLive.CubicLimit

noncomputable section
namespace YoungRuns.HJet

namespace Match
variable {x y z : HJet} {u v w : ℂ → ℂ} {a : ℂ}

theorem hD (hx : Match x u a) (ha : oddRunDen (criticalH*a) ≠ 0) :
    Match (D x) (fun s => waveD criticalH (u s)) (waveD criticalH a) :=
  hx.div hx.denominator ha

theorem hF (hx : Match x u 1) (hy : Match y v 1) :
    Match (F x y) (fun s => ampF criticalH (u s) (v s)) (ampF criticalH 1 1) :=
  (hx.hD den_center).mul (hx.sub (hx.hRoots hy).2)

theorem hC (hx : Match x u 1) (hy : Match y v 1) :
    Match (C x y) (fun s => ampC criticalH (u s) (v s)) (ampC criticalH 1 1) :=
  (((hx.hD den_center).mul (hy.hD den_center)).mul (hy.sub hx)).div
    ((hx.hRoots hy).2.hD den_outer_center) (div_ne_zero outer_center_ne den_outer_center)

theorem hOrd (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (regular x y z) (fun s => ordinary criticalH (u s) (v s) (w s))
      (ordinary criticalH 1 1 1) :=
  ((hx.hF hy).mul (hx.hF hz)).mul (hy.hF hz)

theorem hI (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (termI x y z) (fun s => amplitudeI criticalH (u s) (v s) (w s))
      (amplitudeI criticalH 1 1 1) :=
  ((hx.hC hy).mul (hx.hF hz)).mul (hy.hF hz)

theorem hJ (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (termJ x y z) (fun s => amplitudeJ criticalH (u s) (v s) (w s))
      (amplitudeJ criticalH 1 1 1) :=
  ((hx.hF hy).mul (hx.hF hz)).mul (hy.hC hz)

theorem hGroup (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (group x y z) (fun s => packet criticalH (u s) (v s) (w s) 0 0)
      (packet criticalH 1 1 1 0 0) := by
  simp only [packet, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, plane,
    pow_zero, mul_one]
  exact (((hx.hOrd hy hz).sub (hy.hOrd hx hz)).add (hx.hI hy hz)).add (hx.hJ hy hz)

theorem hScale : Match scale (fun _ => waveScale criticalH) (waveScale criticalH) := by
  let a := one.hF one
  have hn := mul_ne_zero (mul_ne_zero scale_center scale_center) scale_center
  simp only [waveScale,pow_succ,pow_zero,one_mul]
  exact ((a.mul a).mul a).inv hn

theorem hOrigin : Match origin (fun s => wave criticalH (1+s) 1 (1+s)⁻¹ 0 0)
    (wave criticalH 1 1 1 0 0) := by
  obtain ⟨a,b⟩ := three_inputs
  exact hScale.mul (((a.hGroup one b).add (one.hGroup b a)).add (b.hGroup a one))

end Match

theorem origin_interpret : originValue.val = (cornerOriginH : ℂ) := by
  have he : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  unfold HExact.val
  apply congrArg Complex.ofReal
  unfold HExact.real QTwo.real originValue cornerOriginH
  push_cast
  rw [he]
  ring

end YoungRuns.HJet

namespace YoungRuns
open Filter Topology

theorem chart_origin (x : ℝ) :
    chartWave (0,x,0) 0 0 = wave criticalH (1+unitOffset x) 1 (1+unitOffset x)⁻¹ 0 0 := by
  have he : phase (-x) = (phase x)⁻¹ := by simp [phase, Complex.exp_neg]
  simp [chartWave, chartT, chartX, chartY, chartZ, unitOffset, he]

theorem h_origin_jet {F : AngularPoint → ℂ} (h : WallZeros F)
    (hf : ∀ᶠ p in 𝓝 0, F p = chartWave p 0 0) :
    waveJet F = (cornerOriginH : ℂ) := by
  rw [← HJet.origin_interpret, ← HJet.origin_exact]
  apply waveJet_eq_cubic h HJet.Match.hOrigin.trace
  have ht : Tendsto (fun x : ℝ => ((0,x,0) : AngularPoint)) (𝓝[≠] 0) (𝓝 0) :=
    (show Continuous (fun x : ℝ => ((0,x,0) : AngularPoint)) by fun_prop).continuousAt
      |>.tendsto |>.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually hf] with x hx
  rw [hx,chart_origin]

end YoungRuns
