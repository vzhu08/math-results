import AstraLive.YoungRuns1a.GJetTracks
import AstraLive.YoungRuns1a.RootValues

noncomputable section
namespace YoungRuns1a.GJet.Match
open YoungRuns
open Cubic Filter Topology

theorem one : Match (num 1) (fun _ => 1) 1 := by simpa using number 1

theorem three_inputs :
    Match plus (fun z => 1+z) 1 ∧ Match minus (fun z => (1+z)⁻¹) 1 := by
  have h : Match plus (fun z => 1+z) 1 := by simpa using! one.add input
  exact ⟨h,by simpa using! h.inv one_ne_zero⟩

theorem parameter : Match t (fun _ => (1/2)) (1/2) := by
  simpa [t] using number (1/2)

variable {x y : GJet} {u v : ℂ → ℂ} {a : ℂ}

theorem denominator (h : Match x u a) :
    Match (den x) (fun z => runDen ((1/2)*u z)) (runDen ((1/2)*a)) :=
  let hx := parameter.mul h
  (one.sub hx).add (hx.mul hx)

theorem hEnergy (hx : Match x u 1) (hy : Match y v 1) :
    Match (energy x y) (fun z => pairEnergy (1/2) (u z) (v z))
      (pairEnergy (1/2) 1 1) :=
  by
    have h₁ := parameter.mul hx
    have h₂ := parameter.mul hy
    have hd : runDen ((1/2:ℂ)*1) ≠ 0 := by norm_num [runDen]
    simpa only [pairEnergy,runKernel,sq,runDen] using!
      ((h₁.mul h₁).div hx.denominator hd).add ((h₂.mul h₂).div hy.denominator hd)

theorem hReflected (hx : Match x u 1) (hy : Match y v 1) :
    Match (reflected x y) (fun z => reflectedSum (1/2) (u z) (v z))
      (reflectedSum (1/2) 1 1) := by
  have e := hx.hEnergy hy
  have h := (e.add (((hx.mul hy).mul (parameter.mul parameter)).mul (e.sub one))).div
    (parameter.mul (e.sub one)) (by norm_num [pairEnergy_center])
  simpa only [reflectedSum, sq] using! (h.sub hx).sub hy

theorem hDisc (hx : Match x u 1) (hy : Match y v 1) :
    Match (disc x y) (fun z => rootDisc (1/2) (u z) (v z)) (105/4) := by
  have h := hx.hReflected hy
  rw [← rootDisc_center]
  have hc : Match (num 4) (fun _ => 4) 4 := by simpa using number 4
  simpa only [rootDisc,sq] using! (h.mul h).sub ((hc.mul hx).mul hy)

theorem sqrt_at_center :
    Complex.sqrt (105/4) = (GExact.sqrt105 * GExact.rat (1/2)).val := by
  have he := outer_center
  rw [outerRoot,reflectedSum_center,rootDisc_center] at he
  simp only [GExact.val_mul,GExact.val_sqrt105,GExact.val_rat]
  push_cast at he ⊢
  linear_combination -2 * he

theorem hRadical (hx : Match x u 1) (hy : Match y v 1) :
    Match (radical x y) (fun z => Complex.sqrt (rootDisc (1/2) (u z) (v z)))
      (Complex.sqrt (rootDisc (1/2) 1 1)) := by
  let d (z : ℂ) := rootDisc (1/2) (u z) (v z)
  have hd := hx.hDisc hy
  have he : d 0 = 105/4 := hd.at_zero
  have hc : ContinuousAt (fun z => Complex.sqrt (d z)) 0 := by
    have hh : ContinuousAt Complex.sqrt (d 0) := by
      rw [he]
      exact Complex.continuousAt_sqrt (Or.inl (by norm_num))
    exact hh.comp hd.trace.cont
  have hs : Complex.sqrt (d 0) = (GExact.sqrt105 * GExact.rat (1/2)).val := by rw [he,sqrt_at_center]
  constructor
  · rw [radical, eval_root]
    apply hd.trace.root hc hs
    · rw [← sqrt_at_center]
      have hn : Complex.sqrt (105/4) ≠ 0 := by
        rw [sqrt_at_center,GExact.val_mul,GExact.val_sqrt105,GExact.val_rat]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (by norm_num)
      exact fun h => hn (by linear_combination h / 2)
    · exact Eventually.of_forall fun z => by
        change Complex.sqrt (d z) * Complex.sqrt (d z) = d z
        rw [← sq, Complex.sqrt, ← Complex.cpow_mul_nat]
        norm_num
  · rw [hx.at_zero,hy.at_zero]

theorem hRoots (hx : Match x u 1) (hy : Match y v 1) :
    Match (inner x y) (fun z => innerRoot (1/2) (u z) (v z)) (innerRoot (1/2) 1 1) ∧
    Match (outer x y) (fun z => outerRoot (1/2) (u z) (v z)) (outerRoot (1/2) 1 1) := by
  have h : Match (num (1/2)) (fun _ => (2:ℂ)⁻¹) (2:ℂ)⁻¹ := by
    simpa [one_div] using number (1/2)
  have hs := hx.hReflected hy
  have hd := hx.hRadical hy
  simp only [innerRoot,outerRoot,div_eq_mul_inv]
  exact ⟨(hs.add hd).mul h, (hs.sub hd).mul h⟩

end YoungRuns1a.GJet.Match
