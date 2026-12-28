import AstraLive.GrowthFilter
import AstraLive.GrowthPoly

namespace NonnegativeControl
open Polynomial Filter Topology
namespace GrowthFilterBound

private lemma commute (L : List ℂ) (z : ℂ) (δ : ℝ) (P : ℂ[X]) :
    derivative (filtered L z δ P) = filtered L z δ (derivative P) := by
  induction L generalizing P with
  | nil => rw [filtered_nil, filtered_nil]
  | cons u L ih =>
    rw [filtered_cons, ih, filtered_cons, GrowthFilter.single_apply,
      GrowthFilter.single_apply, derivative_smul, map_sub, derivative_smul,
      derivative_smul, taylor_derivative]

private lemma uniform_sum (S : Finset ℂ) (n : ℕ) (c : ℂ → ℕ → ℝ → ℂ)
    (h : ∀ z : ℂ, ∀ j ≤ n, ∃ w : ℂ, Tendsto (c z j) (𝓝[>] 0) (𝓝 w)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ S,
      ∑ j ∈ Finset.range (n+1), ‖c z j δ‖ * ((j:ℝ)+1) ≤ B := by
  have hex (z : ℂ) (j : ℕ) : ∃ w : ℂ, j ≤ n → Tendsto (c z j) (𝓝[>] 0) (𝓝 w) := by
    by_cases hj : j ≤ n
    · obtain ⟨w,hw⟩ := h z j hj
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose w hw using hex
  let W := fun z => ∑ j ∈ Finset.range (n+1), ‖w z j‖ * ((j:ℝ)+1)
  have hw0 (z : ℂ) : 0 ≤ W z := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨(∑ z ∈ S, W z) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun z _ => hw0 z) one_pos, ?_⟩
  refine (eventually_all_finset S).mpr fun z hz => ?_
  have lim : Tendsto (fun δ => ∑ j ∈ Finset.range (n+1), ‖c z j δ‖ * ((j:ℝ)+1))
      (𝓝[>] 0) (𝓝 (W z)) := by
    apply tendsto_finsetSum
    intro j hj
    exact (hw z j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).norm.mul_const _
  have hle : W z ≤ ∑ u ∈ S, W u := Finset.single_le_sum (fun u _ => hw0 u) hz
  exact (lim.eventually_lt_const (lt_add_of_le_of_pos hle one_pos)).mono (fun _ hδ => hδ.le)

private lemma bound_sum {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Finset.range (n+1))
    {c a : ℕ → ℂ} {B D : ℝ} (hc : ∑ j ∈ Finset.range (n+1), ‖c j‖ * ((j:ℝ)+1) ≤ B)
    (hD : 0 ≤ D) (ha : ∀ j ∈ s, ‖a j‖ ≤ ((j:ℝ)+1)*D) :
    ‖∑ j ∈ s, c j * a j‖ ≤ B * D := by
  have hle : ∑ j ∈ s, ‖c j‖ * ((j:ℝ)+1) ≤ B :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by positivity)).trans hc
  apply le_trans (norm_sum_le _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hD)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha j hj) (norm_nonneg _)

private lemma estimates {L : List ℂ} {z : ℂ} {δ : ℝ} {n : ℕ}
    {c : ℕ → ℂ} {B D : ℝ} (hc : ∑ j ∈ Finset.range (n+1), ‖c j‖ * ((j:ℝ)+1) ≤ B)
    (hD : 0 ≤ D) (P : ℂ[X]) (hp : P.natDegree ≤ n) (x : ℝ)
    (he : ∀ H : ℂ[X], H.natDegree ≤ n →
      (filtered L z δ H).eval (x:ℂ) =
        ∑ j ∈ Finset.range (n+1), c j * (taylor (x:ℂ) H).coeff j)
    (ha : ∀ j : ℕ, 0 < j → ‖(taylor (x:ℂ) P).coeff j‖ ≤ D) :
    ‖(filtered L z δ P).eval (x:ℂ) - c 0 * P.eval (x:ℂ)‖ ≤ B * D ∧
      ‖(derivative (filtered L z δ P)).eval (x:ℂ)‖ ≤ B * D := by
  constructor
  · have h0 : 0 ∈ Finset.range (n+1) := by simp
    rw [he P hp, ← Finset.sum_erase_add _ _ h0, coeff_zero_eq_eval_zero, taylor_eval,
      zero_add, add_sub_cancel_right]
    apply bound_sum (Finset.erase_subset _ _) hc hD
    intro j hj
    exact (ha j (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)).trans
      (le_mul_of_one_le_left hD (by simp))
  · have hpd := (natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hp)
    rw [commute, he _ hpd, taylor_derivative]
    apply bound_sum (Finset.Subset.refl _) hc hD
    intro j _
    rw [coeff_derivative, norm_mul]
    have hj : ‖(j:ℂ)+1‖ = (j:ℝ)+1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hj, mul_comm]
    exact mul_le_mul_of_nonneg_left (ha _ (Nat.succ_pos j)) (by positivity)

private lemma main_bound {x y c : ℂ} {B d K : ℝ} (hd : 0 < d)
    (he : ‖y - c*x‖ ≤ d * ‖x‖) (hc : ‖c‖ ≤ B)
    (hk : B + d ≤ K) (hi : d⁻¹ ≤ K) :
    ‖y‖ ≤ K * ‖x‖ ∧ (2*d ≤ ‖c‖ → ‖x‖ ≤ K * ‖y‖) := by
  have h1 := norm_sub_norm_le y (c*x)
  have h2 := norm_sub_norm_le (c*x) y
  rw [norm_mul] at h1
  rw [norm_mul, norm_sub_rev] at h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show ‖c‖ + d ≤ K by linarith) (norm_nonneg x)]
  · intro hl
    apply le_trans _ (mul_le_mul_of_nonneg_right hi (norm_nonneg y))
    rw [le_inv_mul_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg x)]

end GrowthFilterBound
open GrowthFilterBound

theorem filtered_bound (L : List ℂ) (u : ℂ) (hu : u ∉ L) (S : Finset ℂ) (n : ℕ) :
    ∃ R K : ℝ, 0 < R ∧ 1 ≤ K ∧ ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ z ∈ S,
      ∀ P : Polynomial ℂ, P.natDegree ≤ n → ∀ x : ℝ,
        (∀ v ∈ P.roots, R ≤ |x-v.re|) →
          let Q := filtered L z δ P
          ‖Q.eval (x:ℂ)‖ ≤ K * ‖P.eval (x:ℂ)‖ ∧
          ‖Q.derivative.eval (x:ℂ)‖ ≤ K * ‖P.eval (x:ℂ)‖ ∧
          (z = u → ‖P.eval (x:ℂ)‖ ≤ K * ‖Q.eval (x:ℂ)‖) := by
  choose c hc h0 he using fun z => filtered_coeff L z n
  obtain ⟨B,hB,hbound⟩ := uniform_sum S n c hc
  let p := (L.map fun v => u-v).prod
  have hpn : p ≠ 0 := by
    apply List.prod_ne_zero
    intro h
    obtain ⟨v,hv,e⟩ := List.mem_map.mp h
    exact hu ((sub_eq_zero.mp e).symm ▸ hv)
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr hpn
  let d := ‖p‖ / 4
  have hd : 0 < d := by unfold d; positivity
  have hcoeff : ∀ᶠ δ : ℝ in 𝓝[>] 0, 2*d < ‖c u 0 δ‖ :=
    (h0 u).norm.eventually_const_lt (show 2*d < ‖p‖ by unfold d; linarith)
  obtain ⟨R,hR,hr⟩ := growth_taylor n (div_pos hd hB)
  let K := max 1 (max (B+d) d⁻¹)
  have hk : B + d ≤ K := le_max_of_le_right (le_max_left _ _)
  have hi : d⁻¹ ≤ K := le_max_of_le_right (le_max_right _ _)
  refine ⟨R,K,hR,le_max_left _ _,?_⟩
  filter_upwards [hbound, hcoeff, eventually_mem_nhdsWithin] with δ hδ hcδ hδ0
  intro z hz P hP x hx
  have hsum := hδ z hz
  have hc0 : ‖c z 0 δ‖ ≤ B := by
    have h0' := (Finset.single_le_sum (f := fun j => ‖c z j δ‖ * ((j:ℝ)+1))
      (fun j _ => by positivity) (show 0 ∈ Finset.range (n+1) by simp)).trans hsum
    simpa using h0'
  have hb := estimates (c := fun j => c z j δ) hsum
    (mul_nonneg (div_pos hd hB).le (norm_nonneg _)) P hP x
    (fun H hH => he z δ hδ0 H hH x) (hr P hP x hx)
  rw [← mul_assoc, mul_div_cancel₀ _ hB.ne'] at hb
  have hm := main_bound hd hb.1 hc0 hk hi
  exact ⟨hm.1, hb.2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun hzu => hm.2 (by rw [hzu]; exact hcδ.le)⟩

end NonnegativeControl
