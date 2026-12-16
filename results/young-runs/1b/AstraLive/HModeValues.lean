import AstraLive.HGeometricSum

noncomputable section
namespace YoungRuns.HJet
open Filter Topology

theorem seq_append (us vs : List Mode) (z : ℂ) :
    seq (us ++ vs) z = seq us z + seq vs z := by
  induction us with
  | nil => simp [seq]
  | cons u us ih =>
    change sample (u z) + seq (us ++ vs) z = sample (u z) + seq us z + seq vs z
    rw [ih, add_assoc]

theorem seq_swap (us : List Mode) (z : ℂ) (i j : ℕ) :
    seq (us.map fun u s => (u s).swap) z i j = seq us z j i := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change sample (u z).swap i j + seq _ z i j = sample (u z) j i + seq us z j i
    rw [ih]
    simp only [sample,WaveTerm.swap,mul_comm ((u z).y ^ i)]

theorem seq_fields (u v w : Variable) (s : ℂ) :
    seq (fields u v w) s =
      waveScale criticalH • packet criticalH (u s) (v s) (w s) := by
  funext i j
  simp only [fields,seq,List.foldr_cons,List.foldr_nil,sample,packet,plane,Pi.add_apply,
    Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem seq_errors (u v w : Variable) (s : ℂ) :
    seq (errors u v w) s =
      waveScale criticalH • remnant criticalH (u s) (v s) (w s) := by
  funext i j
  simp only [errors,seq,List.foldr_cons,List.foldr_nil,sample,remnant,Pi.add_apply,
    Pi.zero_apply,Pi.smul_apply,smul_eq_mul,defectI_poles,defectJ_poles]
  ring

theorem seq_left (x : ℝ) (i j : ℕ) :
    seq leftModes (unitOffset x) i j = chartWave (0,x,0) j i := by
  have he : phase (-x) = (phase x)⁻¹ := by simp [phase, Complex.exp_neg]
  rw [leftModes, seq_swap, packets, seq_append, seq_append, seq_fields,seq_fields,seq_fields]
  simp [chartWave,chartT,chartX,chartY,chartZ,unitOffset,he,wave,lineP,lineO,lineN,mul_add]

theorem seq_right (x : ℝ) :
    seq rightModes (unitOffset x) = chartError (0,x,0) := by
  have he : phase (-x) = (phase x)⁻¹ := by simp [phase, Complex.exp_neg]
  rw [rightModes, packets, seq_append, seq_append, seq_errors,seq_errors,seq_errors]
  simp [chartError,chartT,chartX,chartY,chartZ,unitOffset,he,residual,lineP,lineO,lineN,smul_add]

theorem sample_tail {p : WaveTerm ℂ} (h : ‖p.x‖ < 1) (i j : ℕ) :
    sample p.tail i j - sample p.tail (i+1) j = sample p i j := by
  have hn : 1-p.x ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at h
    exact lt_irrefl _ h
  unfold sample WaveTerm.tail
  simp only [pow_succ]
  field_simp

theorem seq_tail {us : List Mode} {z : ℂ} (h : Fit 1 us z) (i j : ℕ) :
    let vs := us.map (fun u s => (u s).tail)
    seq vs z i j - seq vs z (i+1) j = seq us z i j := by
  induction us with
  | nil => simp [seq]
  | cons u us ih =>
    have ht := ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))
    have hp := sample_tail (p := u z) (by simpa using (h u List.mem_cons_self).1) i j
    simp only [seq, List.map_cons, List.foldr_cons, Pi.add_apply] at ht ⊢
    rw [add_sub_add_comm,hp,ht]

theorem angle_line : Tendsto (fun x : ℝ => ((0,x,0) : AngularPoint)) (𝓝[≠] 0) (𝓝 0) :=
  (show Continuous (fun x : ℝ => ((0,x,0) : AngularPoint)) by fun_prop).continuousAt
    |>.tendsto |>.mono_left nhdsWithin_le_nhds

end YoungRuns.HJet
