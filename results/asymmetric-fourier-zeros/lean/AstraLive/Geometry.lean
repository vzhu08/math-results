import AstraLive.Spread
import AstraLive.Packing
import AstraLive.Growth
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier


variable {s : ℝ → ℝ} {L : Set ℝ} {α C : ℝ}

lemma Spread.localGap (hs : Spread s L α C) (hm : MonotoneOn s (Ici 0))
    {R w : ℝ} (hw : w ≤ 1) (hc : 0 < C)
    (hp : max C (s (R+1)) * w ≤ α) (x : ℝ) (hx : x ∈ L)
    (y : ℝ) (hy : y ∈ L) (hb : |y| ≤ R) (hne : x ≠ y) : w ≤ |x-y| := by
  by_cases h : 1 ≤ |x-y|
  · exact hw.trans h
  have hR : |x| ≤ R+1 := by
    have h' := abs_add_le (x-y) y
    rw [sub_add_cancel] at h'
    linarith
  exact le_of_mul_le_mul_left
    (hp.trans (hs.bound hm hx hy hR (by linarith) hne)) (hc.trans_le (le_max_left _ _))

lemma Spread.isolated (hs : Spread s L α C) (hm : MonotoneOn s (Ici 0))
    (ha : 0 < α) (hc : 0 < C) (y : ℝ) (hy : y ∈ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ L, x ≠ y → r ≤ |x-y| := by
  let r := min 1 (α / max C (s (|y|+1)))
  have hp : 0 < max C (s (|y|+1)) := hc.trans_le (le_max_left _ _)
  refine ⟨r, lt_min zero_lt_one (div_pos ha hp), fun x hx =>
    hs.localGap hm (min_le_left _ _) hc ?_ x hx y hy le_rfl⟩
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_right _ _)

lemma Spread.clip (hs : Spread s L α C) (hm : MonotoneOn s (Ici 0))
    (ha : 0 < α) (hc : 0 < C) {R : ℝ} (hR : 0 ≤ R) :
    ∃ E : Finset ℝ, ∀ x, x ∈ E ↔ x ∈ L ∧ |x| ≤ R := by
  let t := max C (s R)
  have ht : 0 < t := hc.trans_le (le_max_left _ _)
  obtain ⟨E,he,_⟩ := packed {x | x ∈ L ∧ |x| ≤ R} hR (div_pos ha ht)
    (fun _ h => h.2) (fun x hx y hy hn => (div_le_iff₀ ht).mpr (by
      rw [mul_comm]
      exact hs.bound hm hx.1 hy.1 hx.2 hy.2 hn))
  exact ⟨E,he⟩

lemma Spread.finite (hs : Spread s L α C) (hm : MonotoneOn s (Ici 0))
    (ha : 0 < α) (hc : 0 < C) (R : ℝ) :
    {x | x ∈ L ∧ rad x ≤ R}.Finite := by
  obtain ⟨E,he⟩ := hs.clip hm ha hc (abs_nonneg R)
  refine E.finite_toSet.subset ?_
  rintro x ⟨hx,h⟩
  unfold rad at h
  exact (he x).mpr ⟨hx, by linarith [le_abs_self R]⟩

lemma size_bound {K B R t w τ : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hh : t ≤ K * R) (hw : 0 < w) (hτ : τ < 1)
    (h : w⁻¹ ≤ B * R ^ τ) :
    2 * (t/2 + 1) * w⁻¹ + 1 ≤ ((K+2)*B+1) * R^2 := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hpow : R ^ τ ≤ R := (Real.rpow_le_rpow_of_exponent_le hR hτ.le).trans_eq (Real.rpow_one R)
  have hb : w⁻¹ ≤ B * R := h.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  have h1 : 2 * (t/2+1) ≤ (K+2) * R := by linarith
  have h2 := mul_le_mul h1 hb (by positivity) (by positivity)
  nlinarith [one_le_pow₀ hR (n := 2)]

end AsymmetricFourier
