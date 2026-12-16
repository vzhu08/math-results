import AstraLive.YoungRuns1a.GWeightedLimit

noncomputable section
namespace YoungRuns1a.GJet
open Filter Topology YoungRuns

theorem dot_left (w : Lattice) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), dot (leftColumn x) w = leftWave (damp w) (joint x) := by
  have hs : ‖(3/4:ℂ)‖ * 1 < 1 := by norm_num
  filter_upwards [offset_limit.eventually (fit_near describes_left hs)] with x hx
  have hl := synth_lift hx
  rw [← (dot_cells (leftColumn x) w hl.outside).tsum_eq,leftWave,joint,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq (fun q : Cell =>
      leftCoeff (damp w) q * waveColumns (radialT 0) q (cutRay x))]
  apply tsum_congr
  rintro ⟨i,j⟩
  change (synth _ _ _).val (i,j) * w.val (i,j) =
    (damp w).val (liftCell (i,j)) * waveColumns _ (j,i) _
  rw [hl.inside,seq_left,damp_coord]
  simp only [liftCell,waveColumns]
  ring

theorem pair_unadjusted (S : Setup) :
    (total leftTerms rightTerms).val =
      cubicRate⁻¹ * S.H.left (S.error cubicRate adjustMass) 0 := by
  refine pairing_extract.limit
    (fit_near (d := 3/4) describes_left (by norm_num))
    (fit_near (d := 4/3) describes_right (by norm_num)) (by norm_num) (right_limit S) ?_
  apply Limit.angular (S.H.sl (S.error cubicRate adjustMass)).continuous
  filter_upwards [dot_left (liftedError S),cutRay_small S.box.pos] with x hx h
  unfold leftColumn at hx
  rw [hx,damp_error,joint,S.H.hl 0 (by rw [norm_zero]; exact S.box.pos.le) _ h,
    cutRay_vand,Complex.ofReal_pow,smul_eq_mul]

theorem test_delta (v : Lattice) (p : Point) : test v (delta p) = v.val p.swap := by
  rw [test_apply,delta,lp.inner_single_right,J_apply,bar_apply]
  simp

theorem test_adjust (v : Lattice) :
    test v adjustMass.val = (1/2) * (v.val (0,0) + v.val (1,0)) := by
  change test v ((1/2:ℂ) • (delta 0 + delta (0,1))) = _
  rw [map_smul,map_add,test_delta,test_delta]
  rfl

theorem mass_germ {a : ℝ} {qs : List Term} {vs : List Mode}
    (h : List.Forall₂ (Describes a) qs vs) :
    Germ (atMass qs) (fun z => (1/2) * (seq vs z 0 0 + seq vs z 1 0)) := by
  induction h with
  | nil => simpa only [seq,List.foldr_nil,Pi.zero_apply,zero_add,mul_zero] using
      (show Germ (atMass []) (fun _ => 0) from Germ.zero)
  | @cons q v qs vs hv _ ih =>
    have hh := ((Match.parameter.germ.mul hv.c).mul (Germ.one.add hv.x)).add ih
    refine Eq.mp (congrArg (Germ (atMass (q::qs))) ?_) hh
    funext z
    simp only [seq,List.foldr_cons,Pi.add_apply,sample,pow_zero,pow_one]
    ring

theorem pair_adjustment (S : Setup) :
    (atMass rightTerms).d.val = probe (S.error cubicRate adjustMass) adjustMass.val := by
  have ht := (unweighted_limit S).map (test adjustMass.val)
  rw [probe,test_symmetric]
  apply YoungRuns.Cubic.Tracks.limit (mass_germ describes_right) offset_limit offset_ne ht
  filter_upwards [right_lift (d := 1) (by norm_num),offset_ne] with x h hx
  have a := h.inside 0 0
  have b := h.inside 1 0
  norm_num at a b
  rw [smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero _ hx),test_symmetric,test_adjust]
  exact congrArg ((1/2:ℂ) * ·) (congrArg₂ (· + ·) a b)

theorem pair_identity (S : Setup) :
    S.left cubicRate adjustMass (S.error cubicRate adjustMass) =
      (total leftTerms rightTerms - (atMass rightTerms).d).val := by
  rw [GExact.val_sub,pair_unadjusted S,pair_adjustment S]
  rfl

end YoungRuns1a.GJet
