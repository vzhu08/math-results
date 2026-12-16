import AstraLive.OddRunEuler

namespace YoungRuns

open scoped BigOperators

/-- Multiplying the ordinary derivative of order `k` by `X^k` replaces
that derivative by this polynomial in the Euler derivative. -/
noncomputable def fallingEuler (K : Type*) [Field K] (k : ℕ) : Polynomial K :=
  ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : K))

/-- Rewrite `∑ a_k(t) D_t^k` in the coordinate `s = center - t` and
multiply by `s^r`. This gives the coefficient multiplying
`fallingEuler K k` acting on the series in `s`. -/
noncomputable def localCoefficient {K : Type*} [Field K] (center : K) (r : ℕ)
    (a : ℕ → Polynomial K) (k : ℕ) : Polynomial K :=
  Polynomial.C ((-1 : K) ^ k) * Polynomial.X ^ (r - k) *
    (a k).comp (Polynomial.C center - Polynomial.X)

end YoungRuns
