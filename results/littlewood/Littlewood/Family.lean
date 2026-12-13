import Littlewood.Orbits
import Papers.arxiv_2608_22078.LaiSprangDescent

/-! Use signs constant on Galois orbits in a larger field, and recover them from
the dyadic coefficients in the smaller field. -/
noncomputable section
open LaurentSeries
open scoped Classical
namespace Littlewood
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]

def act (σ : Gal(L/K)) (z : quadNonresidues L) : quadNonresidues L := by
  let w : Lˣ := Units.map σ.toAlgHom.toMonoidHom z.val
  refine ⟨w, mem_quadNonresidues_iff.mpr ?_⟩
  change (σ (z.val : L)) ^ halfCardSubOne L = -1
  rw [← map_pow, mem_quadNonresidues_iff.mp z.property, map_neg, map_one]

def actEquiv (σ : Gal(L/K)) : Equiv.Perm (quadNonresidues L) where
  toFun := act σ
  invFun := act σ.symm
  left_inv z := Subtype.ext (Units.ext (σ.symm_apply_apply (z.val : L)))
  right_inv z := Subtype.ext (Units.ext (σ.apply_symm_apply (z.val : L)))

lemma descend_series (a : LaiSprangParams L)
    (ha : ∀ k (σ : Gal(L/K)) z, σ (a k z) = (a k (act σ z) : L)) :
    ∃ x : TAdicUnitBall K, ∀ i, algebraMap K L (x.series.coeff i) =
      (laiSprangSeries L a).series.coeff i := by
  let y := laiSprangSeries L a
  have good (n : ℕ) : y.series.coeff (↑n+1) ∈ Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨k,m,⟨j,hj⟩,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
    have hi : (n : ℤ)+1 = (((2*j+1)*2^k : ℕ) : ℤ) := by
      have ht : n.succ = (2*j+1)*2^k := by rw [he, hj, mul_comm]
      simpa only [Nat.cast_succ] using congrArg (Nat.cast : ℕ → ℤ) ht
    unfold y
    rw [hi, coeff_laiSprangSeries_dyadic, map_sum]
    apply Fintype.sum_equiv (actEquiv σ)
    intro z
    rw [map_mul, map_pow, ha k σ z]
    rfl
  choose c hc using good
  refine ⟨(tAdicCoeffEquiv K).symm c, ?_⟩
  intro i
  rw [coeff_series_tAdicCoeffEquiv_symm]
  split
  · exact (hc (i-1).toNat).trans (by rw [show ((i-1).toNat : ℤ)+1 = i by omega])
  · rw [map_zero, (laiSprangSeries L a).coeff_eq_zero_of_le_zero i (by omega)]


lemma spread (d : ℕ) (hq : Odd (Fintype.card K)) (he : Module.finrank K L = d+1) :
    ∃ a : (Fin d → Bool) → quadNonresidues L → Lˣ,
      Function.Injective a ∧ (∀ b (σ : Gal(L/K)) z, σ (a b z) = (a b (act σ z) : L)) := by
  let S : Finset L := (quadNonresidues L).image Units.val
  have hL : Odd (Fintype.card L) := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L)]
    exact hq.pow
  have hs : 2 * S.card = Fintype.card L - 1 := by
    unfold S
    rw [Finset.card_image_of_injective _ Units.val_injective,
      card_quadNonresidues hL, two_mul_halfCardSubOne hL]
  have hc := many_choices K L d (three_le_card_of_odd hq) he S hs
  have hn : (1 : L) ≠ -1 := by
    intro h
    exact two_ne_zero_of_odd hL (by calc
      (2 : L) = 1 + 1 := by ring
      _ = 1 + -1 := congrArg (fun x : L => 1 + x) h
      _ = 0 := add_neg_cancel _)
  obtain ⟨f,hinv,hf⟩ := signs K L d S hc hn
  refine ⟨fun b z => f b (z.val : L), ?_, fun b σ z => hinv b σ (z.val : L)⟩
  intro a b hab
  apply hf a b
  intro z hz
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  exact congrFun hab ⟨u, hu⟩

lemma apart {x y : TAdicUnitBall K} {a b : LaiSprangParams L}
    (ho : Odd (Fintype.card L))
    (hx : ∀ i, algebraMap K L (x.series.coeff i) = (laiSprangSeries L a).series.coeff i)
    (hy : ∀ i, algebraMap K L (y.series.coeff i) = (laiSprangSeries L b).series.coeff i)
    (k : ℕ) (hd : a k ≠ b k) :
    Real.exp (-(((Fintype.card L : ℝ) * Real.log (Fintype.card K)) * 2^k)) ≤ dist x y := by
  have diff : ¬∀ j < halfCardSubOne L,
      x.series.coeff (((2*j+1)*2^k : ℕ) : ℤ) = y.series.coeff (((2*j+1)*2^k : ℕ) : ℤ) := by
    intro he
    apply hd
    apply laiSprangParams_eq_of_dyadic_coeff_eq ho
    intro j hj
    rw [← hx, ← hy, he j hj]
  push Not at diff
  obtain ⟨j,hj,hn⟩ := diff
  have hn' : (x.series - y.series).coeff (((2*j+1)*2^k : ℕ) : ℤ) ≠ 0 := by
    rwa [HahnSeries.coeff_sub, sub_ne_zero]
  have ne : x.series - y.series ≠ 0 := fun eq => hn' (eq ▸ HahnSeries.coeff_zero)
  have bound := HahnSeries.order_le_of_coeff_ne_zero hn'
  have hk : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hidx : (2*j+1)*2^k ≤ Fintype.card L * 2^k :=
    Nat.mul_le_mul_right _ (by have := two_mul_halfCardSubOne ho; omega)
  rw [dist_tAdicUnitBall_def, infNorm_of_ne_zero _ ne, infDeg_def, Real.exp_neg,
    show (Fintype.card L : ℝ) * Real.log (Fintype.card K) * 2 ^ k =
      ((Fintype.card L * 2^k : ℕ) : ℝ) * Real.log (Fintype.card K) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log (by positivity), ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ hk.le (neg_le_neg (bound.trans (by exact_mod_cast hidx)))

end Littlewood
