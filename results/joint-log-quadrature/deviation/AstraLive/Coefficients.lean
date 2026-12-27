import AstraLive.Integrals
import AstraLive.Enclosures

namespace LogMoment.Deviation

noncomputable def coeff (twin : Bool) (j : ℕ) : ℝ :=
  if twin then (j+1:ℝ) * moment j else moment j

noncomputable def series (twin : Bool) (y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 7, coeff twin j * (-y)^j

private lemma shift_holds : shift.Holds 0.3863 := by
  norm_num [Box.Holds,shift,unit]

private lemma one_holds : (Box.exactInt 1).Holds 1 := by
  simpa only [Int.cast_one] using Box.int_holds 1

private lemma succ_holds (j : ℕ) : (Box.exactInt ((j:ℤ)+1)).Holds (j+1:ℝ) := by
  simpa only [Int.cast_add,Int.cast_one,Int.cast_natCast] using Box.int_holds ((j:ℤ)+1)

private lemma power_holds {A : Box} {x : ℝ} (h : A.Holds x) (j : ℕ) :
    (power A j).Holds (x^j) := by
  induction j with
  | zero => rw [power,pow_zero]; exact one_holds
  | succ j ih => rw [power,pow_succ]; exact ih.times h

private lemma mom_holds (hlog : logTwo.Holds (Real.log 2)) (j : ℕ) :
    (mom j).Holds (moment j) := by
  induction j with
  | zero => rw [mom,moment_zero]; exact one_holds
  | succ j ih =>
    have h2 : (Box.exactInt 2).Holds 2 := by
      simpa only [Int.cast_ofNat] using Box.int_holds 2
    have hpos := h2.times (power_holds (hlog.plus shift_holds.negate) (j+1))
    have hneg := (power_holds shift_holds.negate (j+1)).negate
    have hrec := ((succ_holds j).times ih).negate
    rw [mom,moment_succ]
    simp only [sub_eq_add_neg]
    exact (hpos.plus hneg).plus hrec

theorem coefficient_holds (hlog : logTwo.Holds (Real.log 2)) (twin : Bool) (j : ℕ) :
    (coefficient twin j).Holds (coeff twin j) := by
  cases twin
  · exact mom_holds hlog j
  · exact (succ_holds j).times (mom_holds hlog j)

theorem tail_holds (hlog : logTwo.Holds (Real.log 2)) (twin : Bool)
    (Y : Box) (y : ℝ) (hy : Y.Holds y) :
    ∃ T : ℝ, (tailBox twin Y).Holds T ∧
      series twin y = 1 + y * (-(coeff twin 1) + y*T) := by
  have hi := coefficient_holds hlog twin
  have hf := (hi 5).plus (hy.negate.times (hi 6))
  have hg := (hi 4).plus (hy.negate.times hf)
  have hh := (hi 3).plus (hy.negate.times hg)
  have ht := (hi 2).plus (hy.negate.times hh)
  refine ⟨_,ht,?_⟩
  have h0 : coeff twin 0 = 1 := by cases twin <;> simp [coeff,moment_zero]
  unfold series
  norm_num [Finset.sum_range_succ,h0]
  ring

end LogMoment.Deviation
