import AstraLive.Floors
import AstraLive.Lattice

namespace SpecialNumbers

/-- Full characterization for Kimberling's problem 23. -/
theorem classification (r : ℝ) :
    Special r ↔ |r| ≤ 1 ∨ (1 < |r| ∧ BoundedDigits (sign r) (1 / |r|)) := by
  constructor
  · intro h
    rcases le_or_gt |r| 1 with hs | hl
    · exact .inl hs
    refine .inr ⟨hl, (bounded_iff (sign r) (1/|r|) (one_div_nonneg.mpr (abs_nonneg r))).mpr ?_⟩
    obtain ⟨u, ⟨E, _, hu⟩, hf⟩ := special_fits hl h
    obtain ⟨j, hj⟩ := integral_code u E hu
    exact ⟨j, hj.symm ▸ hf⟩
  · rintro (hs | ⟨hl, hb⟩)
    · exact small_special hs
    obtain ⟨j, hj⟩ := (bounded_iff (sign r) (1/|r|) (one_div_nonneg.mpr (abs_nonneg r))).mp hb
    have hn : term j 0 ≠ 0 := by
      intro he
      have h := (hj.1 0).1
      rw [he, mul_zero] at h
      omega
    exact fits_special hl (decode j hn) hj

end SpecialNumbers
