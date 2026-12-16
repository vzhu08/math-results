import AstraLive.YoungRuns1a.GPhysicalErrors

namespace YoungRuns1a
open scoped Classical
noncomputable section

theorem adjustMass_coord (i j : ℕ) :
    restrictQ adjustMass.val i j = if i = 0 ∧ j ≤ 1 then 1/2 else 0 := by
  simp only [restrictQ,adjustMass,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,delta,lp.single_apply,Pi.single_apply]
  rcases j with _|_|j <;> by_cases h : i = 0 <;> simp [Prod.ext_iff,h]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),zero_add]

theorem adjustMass_off {x : Point} (hx : ¬Quadrant x) : adjustMass.val.val x = 0 := by
  have he : x ≠ 0 := fun h => hx (by simp [h,Quadrant])
  have hf : x ≠ (0,1) := fun h => hx (by simp [h,Quadrant])
  simp only [adjustMass,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  simp [delta,lp.single_apply,he,hf]

theorem adjust_kernel_off {x : Point} (hx : ¬Quadrant x) :
    (nearKernel 0 adjustMass.val).val x = 0 := by
  have h (i : Fin 3) : (runWeight (weightedStep (1/2) i) adjustMass.val).val x = 0 := by
    rw [← (run_entry (t := 1/2) (by norm_num) adjustMass.val x i).tsum_eq]
    simp [translate_apply,hx]
  rw [nearKernel, sub_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
      L,walkKernel,sub_apply,one_apply_eq_self,sum_apply,lp.coeFn_sub,Pi.sub_apply,
      lp.coeFn_sum,Finset.sum_apply,adjustMass_off hx]
  simp only [h,Finset.sum_const_zero,sub_zero]

def fixedCoeff (j : ℕ) : ℂ := (1/2:ℂ)^j * cycleCoeff j

def fixedRow : ℕ → ℂ
  | 0 => -1/2
  | j+1 => (fixedCoeff (j+1) + fixedCoeff j)/2

theorem adjust_south (j : ℕ) :
    (∑ n ∈ Finset.range j, jumpTerm (1/2:ℂ) n * restrictQ adjustMass.val 0 (j-(n+1))) -
      restrictQ adjustMass.val 0 j = fixedRow j := by
  rcases j with _|_|j
  · norm_num [fixedRow,adjustMass_coord]
  · norm_num [fixedRow,fixedCoeff,jumpTerm,cycleCoeff,adjustMass_coord]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_eq_zero (s := Finset.range j)
    (by intro i hi; rw [Finset.mem_range] at hi; rw [adjustMass_coord,ite_eq_right (by omega),mul_zero])]
  rw [adjustMass_coord,adjustMass_coord,adjustMass_coord,ite_eq_left (by omega),
    ite_eq_left (by omega),ite_eq_right (by omega),fixedRow]
  unfold jumpTerm fixedCoeff
  ring

theorem adjust_kernel (i j : ℕ) :
    -restrictQ (nearKernel 0 adjustMass.val) i j = (0:ℂ)^i * fixedRow j := by
  rw [nearKernel,sub_zero,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    fieldAction_restrictQ (by norm_num),fieldAction]
  have he (n : ℕ) : restrictQ adjustMass.val (i+(n+1)) j = 0 := by
    rw [adjustMass_coord,ite_eq_right (by omega)]
  have hm (n : ℕ) : jumpTerm (1/2:ℂ) n *
      restrictQ adjustMass.val (i-(n+1)) (j+(n+1)) = 0 := by
    cases n with
    | zero => simp [jumpTerm,cycleCoeff]
    | succ => rw [adjustMass_coord,ite_eq_right (by omega),mul_zero]
  simp only [he,hm,mul_zero,Finset.sum_const_zero,tsum_zero,zero_add,neg_sub]
  cases i with
  | zero => rw [pow_zero,one_mul,adjust_south]
  | succ => simp [adjustMass_coord]

end
end YoungRuns1a
