import Papers.arxiv_2608_22078.LaiSprangDescent
/-! Restrict the Diophantine tests from a finite extension to the ground field. -/

noncomputable section
open LaurentSeries
open scoped Polynomial
namespace Littlewood
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def polyInf (K : Type*) [Field K] : K[X] →+* LaurentSeries K :=
  (RatFunc.toLaurentInf K).toRingHom.comp (algebraMap K[X] (RatFunc K))

lemma polyInf_X : polyInf K Polynomial.X = HahnSeries.single (-1) 1 := by
  change RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) Polynomial.X) = _
  rw [RatFunc.algebraMap_X, RatFunc.toLaurentInf_X]

lemma polyInf_C (a : K) : polyInf K (Polynomial.C a) = HahnSeries.C a := by
  change RatFunc.toLaurentInf K (algebraMap K[X] (RatFunc K) (Polynomial.C a)) = _
  rw [RatFunc.algebraMap_C, RatFunc.toLaurentInf_C]

lemma mapped_coeff {x : LaurentSeries K} {y : LaurentSeries L}
    (h : ∀ i, algebraMap K L (x.coeff i) = y.coeff i) (P : K[X]) (i : ℤ) :
    algebraMap K L ((polyInf K P * x).coeff i) =
      (polyInf L (P.map (algebraMap K L)) * y).coeff i := by
  induction P using Polynomial.induction_on generalizing i with
  | C a =>
    rw [Polynomial.map_C, polyInf_C, polyInf_C]
    change algebraMap K L ((HahnSeries.single 0 a * x).coeff i) =
      (HahnSeries.single 0 _ * y).coeff i
    rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, map_mul, h]
  | add P Q hp hq =>
    rw [Polynomial.map_add, map_add, map_add, add_mul, add_mul,
      HahnSeries.coeff_add, HahnSeries.coeff_add, map_add, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X,
      map_mul (polyInf K), map_mul (polyInf L),
      polyInf_X, polyInf_X, mul_comm _ (HahnSeries.single _ _),
      mul_comm (polyInf L _) (HahnSeries.single _ _), mul_assoc (HahnSeries.single (-1) (1:K)), mul_assoc (HahnSeries.single (-1) (1:L)),
      HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul, ih]

lemma norm_eq_pow {x : LaurentSeries K} {y : LaurentSeries L}
    (h : ∀ i, algebraMap K L (x.coeff i) = y.coeff i)
    (q : ℝ) (m : ℕ) (hm : m ≠ 0) :
    infNorm (q ^ m) y = infNorm q x ^ m := by
  by_cases hx : x = 0
  · have hy : y = 0 := by ext i; simp [← h, hx]
    simp [hy, hx, zero_pow hm]
  have hy : y ≠ 0 := by
    intro he
    apply hx
    ext i
    apply (algebraMap K L).injective
    simp [h, he]
  have ord : y.orderTop = x.orderTop := by
    apply le_antisymm
    · rw [HahnSeries.le_orderTop_iff_forall]
      exact fun j hj => (map_eq_zero_iff _ (algebraMap K L).injective).mp <|
        (h j).trans ((HahnSeries.le_orderTop_iff_forall.mp le_rfl) j hj)
    · rw [HahnSeries.le_orderTop_iff_forall]
      intro j hj
      rw [← h, (HahnSeries.le_orderTop_iff_forall.mp le_rfl) j hj, map_zero]
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hy,
    ← HahnSeries.order_eq_orderTop_of_ne_zero hx, WithTop.coe_inj] at ord
  rw [infNorm_def, infNorm_def, ite_eq_right hy, ite_eq_right hx, ord,
    ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

theorem mark_descent [Fintype K] [Fintype L] {x : TAdicUnitBall K} {y : TAdicUnitBall L}
    (h : ∀ i, algebraMap K L (x.series.coeff i) = y.series.coeff i)
    (hy : 0 < tAdicMark L y) : x ∈ tAdicExceptionalSet K := by
  let m := Module.finrank K L
  have hm : m ≠ 0 := Module.finrank_pos.ne'
  have hc : (Fintype.card L : ℝ) = (Fintype.card K : ℝ)^m := by
    exact_mod_cast (Module.card_eq_pow_finrank (K := K) (V := L))
  have hq : 0 < (Fintype.card K : ℝ) := by positivity
  let c := min (tAdicMark L y) 1
  have cp : 0 < c := lt_min hy zero_lt_one
  refine mem_tAdicExceptionalSet_iff.mpr (cp.trans_le ?_)
  rw [le_tAdicMark_iff_forall_poly_pow]
  intro P hP k
  have hP' : P.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hP
  have ht := (le_tAdicMark_iff_forall_poly_pow.mp (le_refl (tAdicMark L y))) _ hP' k
  have hn := norm_eq_pow (K := K) (L := L)
    (x := infFracPart K (polyInf K (P * Polynomial.X ^ k) * x.series))
    (y := infFracPart L (polyInf L ((P.map (algebraMap K L)) * Polynomial.X ^ k) * y.series))
    (by
      intro i
      rw [coeff_infFracPart, coeff_infFracPart]
      split
      · have hh := mapped_coeff h (P * Polynomial.X ^ k) i
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X] at hh
        exact hh
      · exact map_zero _) (Fintype.card K : ℝ) m hm
  simp only [polyInf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hn
  rw [infNorm_toLaurentInf_poly _ hP', Polynomial.natDegree_map, hc, hn, ← pow_mul,
    mul_comm m, pow_mul, ← mul_pow] at ht
  rw [infNorm_toLaurentInf_poly _ hP]
  apply (pow_le_pow_iff_left₀ cp.le (mul_nonneg (by positivity) (infNorm_nonneg hq.le _)) hm).mp
  exact (pow_le_of_le_one cp.le (min_le_right _ _) hm).trans ((min_le_left _ _).trans ht)

end Littlewood
