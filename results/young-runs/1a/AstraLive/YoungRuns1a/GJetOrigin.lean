import AstraLive.YoungRuns1a.GJetReflect
import AstraLive.YoungRuns1a.GJetCertificate
import AstraLive.YoungRuns1a.Detection

noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns

namespace Match
variable {x y z : GJet} {u v w : ℂ → ℂ} {a : ℂ}

theorem den_center : runDen ((1/2:ℂ)*1) ≠ 0 := by norm_num [runDen]

theorem hD (hx : Match x u a) (ha : runDen ((1/2)*a) ≠ 0) :
    Match (D x) (fun s => waveD (1/2) (u s)) (waveD (1/2) a) :=
  hx.div hx.denominator ha

theorem hF (hx : Match x u 1) (hy : Match y v 1) :
    Match (F x y) (fun s => ampF (1/2) (u s) (v s)) (ampF (1/2) 1 1) :=
  (hx.hD den_center).mul (hx.sub (hx.hRoots hy).2)

theorem hC (hx : Match x u 1) (hy : Match y v 1) :
    Match (C x y) (fun s => ampC (1/2) (u s) (v s)) (ampC (1/2) 1 1) :=
  (((hx.hD den_center).mul (hy.hD den_center)).mul (hy.sub hx)).div
    ((hx.hRoots hy).2.hD den_outer_center) (div_ne_zero outer_center_ne den_outer_center)

theorem hOrd (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (regular x y z) (fun s => ordinary (1/2) (u s) (v s) (w s))
      (ordinary (1/2) 1 1 1) :=
  ((hx.hF hy).mul (hx.hF hz)).mul (hy.hF hz)

theorem hI (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (termI x y z) (fun s => amplitudeI (1/2) (u s) (v s) (w s))
      (amplitudeI (1/2) 1 1 1) :=
  ((hx.hC hy).mul (hx.hF hz)).mul (hy.hF hz)

theorem hJ (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (termJ x y z) (fun s => amplitudeJ (1/2) (u s) (v s) (w s))
      (amplitudeJ (1/2) 1 1 1) :=
  ((hx.hF hy).mul (hx.hF hz)).mul (hy.hC hz)

theorem hGroup (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    Match (group x y z) (fun s => packet (1/2) (u s) (v s) (w s) 0 0)
      (packet (1/2) 1 1 1 0 0) := by
  simp only [packet, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, plane,
    pow_zero, mul_one]
  exact (((hx.hOrd hy hz).sub (hy.hOrd hx hz)).add (hx.hI hy hz)).add (hx.hJ hy hz)

theorem hScale : Match scale (fun _ => waveScale (1/2)) (waveScale (1/2)) := by
  let a := one.hF one
  have hn := mul_ne_zero (mul_ne_zero scale_center scale_center) scale_center
  simp only [waveScale,pow_succ,pow_zero,one_mul]
  exact ((a.mul a).mul a).inv hn

theorem hOrigin : Match origin (fun s => wave (1/2) (1+s) 1 (1+s)⁻¹ 0 0)
    (wave (1/2) 1 1 1 0 0) := by
  obtain ⟨a,b⟩ := three_inputs
  exact hScale.mul (((a.hGroup one b).add (one.hGroup b a)).add (b.hGroup a one))

end Match

theorem origin_interpret : originValue.val = (cornerOrigin : ℂ) + 1/2 := by
  simp only [GExact.val,originValue,Q105.zero_real]
  unfold Q105.real cornerOrigin
  push_cast
  ring

end YoungRuns1a.GJet

namespace YoungRuns1a
open Filter Topology
open scoped Classical

def adjustMass : rapidSpace :=
  ⟨(1/2:ℂ) • (delta 0 + delta (0,1)),
    rapidSpace.smul_mem _ (rapidSpace.add_mem (delta_rapid _) (delta_rapid _))⟩

theorem adjustMass_val : adjustMass.val.val 0 = 1/2 := by
  simp only [adjustMass,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  simp [delta,lp.single_apply,Prod.ext_iff]

theorem left_source (q : Local) :
    leftWave source.val q = wave (radialT q.1) (X q.2) (Y q.2) (Z q.2) 0 0 := by
  rw [leftWave,tsum_eq_single (0,0)]
  · have he : liftCell (0,0).swap = 0 := rfl
    simp only [leftCoeff,he,source,mass,lp.single_apply,Pi.single_eq_same,one_mul]
    rfl
  · intro p hp
    have hn : liftCell p.swap ≠ 0 := by
      intro h
      have he : p.swap = (0,0) := lift_injective h
      exact hp (by simpa using congrArg Prod.swap he)
    simp [leftCoeff,source,mass,lp.single_apply,hn]

theorem Setup.origin_value (S : Setup) :
    S.left cubicRate adjustMass source = (cornerOrigin : ℂ) := by
  have hu := ((S.H.sl source).continuous.tendsto 0).comp joint_limit
  have he := cubic_limit GJet.Match.hOrigin.trace hu (by
    filter_upwards [cutRay_small S.box.pos] with x hx
    have hl := S.H.hl 0 (by rw [norm_zero]; exact S.box.pos.le) _ hx source
    obtain ⟨h₁,h₂,h₃⟩ := cutRay_turn x
    rw [left_source,cutRay_vand,Complex.ofReal_pow,h₁,h₂,h₃] at hl
    simpa only [joint,Function.comp_apply,radialT,sub_zero,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat] using hl.symm)
  change GJet.origin.d.val = _ at he
  rw [GJet.origin_exact,GJet.origin_interpret] at he
  rw [left,← he,probe,source,test_mass,adjustMass_val]
  ring

end YoungRuns1a
