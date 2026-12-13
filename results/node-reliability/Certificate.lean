/- Lean 4.36, core only. Integer sign tests from the research note.
   This certificate covers arithmetic. The counting argument, differentiation
   and interpretation of signs as inflections are in the accompanying proof. -/

namespace NodeReliability

/-- d^31 D₃₀(a/d), at failure probability q = a/d. -/
def scaled (a d : Int) : Int :=
  (4*d - 6*a) * d^30 +
    31 * a^29 * (30*d^2 + 960*a*d - 1056*a^2)

/-- In order of increasing operational probability p. -/
theorem fourBounds :
    scaled 19 20 < -79 * 20^31 ∧ scaled 9 10 > 55 * 10^31 ∧
    100 * scaled 7 10 < -(10^31) ∧ 25 * scaled 2 3 > 3^31 := by
  decide +kernel

/-- 5859 (7/10)^29 < 19/100, the base case of the uniform estimate. -/
theorem uniformBase : 100 * 5859 * 7^29 < 19 * 10^29 := by
  decide +kernel

#print axioms fourBounds
#print axioms uniformBase

end NodeReliability
