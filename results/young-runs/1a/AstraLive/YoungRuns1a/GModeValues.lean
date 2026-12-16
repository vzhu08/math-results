import AstraLive.YoungRuns1a.GGeometricSum

noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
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
      waveScale (1/2) • packet (1/2) (u s) (v s) (w s) := by
  funext i j
  simp only [fields,seq,List.foldr_cons,List.foldr_nil,sample,packet,plane,Pi.add_apply,
    Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem seq_errors (u v w : Variable) (s : ℂ) :
    seq (errors u v w) s =
      waveScale (1/2) • remnant (1/2) (u s) (v s) (w s) := by
  funext i j
  simp only [errors,seq,List.foldr_cons,List.foldr_nil,sample,remnant,Pi.add_apply,
    Pi.zero_apply,Pi.smul_apply,smul_eq_mul,defectI,defectJ,pole_factor,mul_pow]
  ring

theorem seq_left (x : ℝ) (i j : ℕ) :
    seq leftModes (offset x) i j =
      wave (radialT 0) (X (cutRay x)) (Y (cutRay x)) (Z (cutRay x)) j i := by
  obtain ⟨hx,hy,hz⟩ := cutRay_turn x
  rw [leftModes,seq_swap,packets,seq_append,seq_append,seq_fields,seq_fields,seq_fields,hx,hy,hz]
  simp only [radialT,sub_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    wave,lineP,lineO,lineN,smul_add]

theorem fixed_coeff (j : ℕ) :
    fixedCoeff j = (rateN * ((1/2)*rateP)^j - rateP * ((1/2)*rateN)^j) / (rateP-rateN) := by
  rw [fixedCoeff,cycle_poles,mul_pow,mul_pow]
  ring

theorem fixed_identity (s : ℂ) (j : ℕ) :
    fixedPart rateP rateN s * (1/2*rateP)^j - fixedPart rateN rateP s * (1/2*rateN)^j +
      s^3 * (0:ℂ)^j = s^3 * fixedRow j := by
  unfold fixedPart
  cases j with
  | zero =>
    have hp : rateP⁻¹ = rateN := (eq_inv_of_mul_eq_one_right rates_mul).symm
    have hn : rateN⁻¹ = rateP := (eq_inv_of_mul_eq_one_left rates_mul).symm
    rw [fixedRow,pow_zero,pow_zero,pow_zero,mul_inv_rev,mul_inv_rev,hp,hn]
    field_simp [rates_ne]
    have ha := rates_add
    rw [show rateN = 1-rateP by linear_combination ha]
    ring
  | succ j =>
    rw [fixedRow,fixed_coeff,fixed_coeff,pow_succ ((1/2)*rateP),pow_succ ((1/2)*rateN),
      zero_pow (by omega)]
    field_simp [rates_ne,rateP_ne,rateN_ne]
    ring

theorem seq_fixed (s : ℂ) :
    seq fixedModes s = -(s^3) • restrictQ (nearKernel 0 adjustMass.val) := by
  funext i j
  simp only [fixedModes,seq,List.foldr_cons,List.foldr_nil,sample,Pi.add_apply,Pi.zero_apply,
    Pi.smul_apply,smul_eq_mul]
  rw [neg_mul (s^3),← mul_neg (s^3),adjust_kernel,mul_left_comm (s^3) ((0:ℂ)^i),← fixed_identity s j]
  ring

theorem seq_right (x : ℝ) :
    seq rightModes (offset x) = residue (joint x) +
      -(offset x ^ 3) • restrictQ (nearKernel 0 adjustMass.val) := by
  obtain ⟨hx,hy,hz⟩ := cutRay_turn x
  rw [rightModes,seq_append,seq_fixed,packets,seq_append,seq_append,seq_errors,seq_errors,seq_errors]
  simp only [residue,joint,hx,hy,hz,radialT,sub_zero,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,residual,lineP,lineO,lineN,smul_add]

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

end YoungRuns1a.GJet
