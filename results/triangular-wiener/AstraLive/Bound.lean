import AstraLive.Gram
import AstraLive.Tail
import AstraLive.Path

/-! Domination by adjacent weights, including the two extreme traces. -/
noncomputable section
open Matrix Finset ComplexConjugate
open scoped InnerProductSpace

namespace Wiener
variable {n : ℕ} {A : ℝ} {X T : Mat n}

lemma trace_le (h : admissible A X T) : A ≤ ∑ i, ‖X i i‖ := by
  rw [← h.2.2.1]
  exact norm_sum_le _ _

private lemma trace_row {u v : V n → Space n}
    (h : ∀ i j, i < j → ⟪u i, v j⟫_ℂ = X i j) (hT : ∀ i j, j ≤ i → T i j = 0) :
    (X * Tᴴ).trace = ∑ i : Fin n, ⟪u i.castSucc, ∑ j, conj (T i.castSucc j) • v j⟫_ℂ := by
  have last (j : V n) : T (Fin.last n) j = 0 := hT _ _ (Fin.le_last j)
  rw [trace, Fin.sum_univ_castSucc]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, starRingEnd_apply,
    last, star_zero, mul_zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_right]
  rcases lt_or_ge i.castSucc j with hj | hj
  · rw [h _ _ hj]; exact mul_comm _ _
  · simp [hT _ _ hj]

private lemma young (x y : Space n) {w : ℝ} (hw : 0 < w) :
    2 * ‖⟪x,y⟫_ℂ‖ ≤ ‖x‖^2 / w + w * ‖y‖^2 := by
  calc
    _ ≤ 2 * (‖x‖ * ‖y‖) := by gcongr; exact norm_inner_le_norm x y
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg (‖x‖ - w * ‖y‖)]

theorem majorize (h : admissible A X T) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hm : Monotone w) :
    2 * value X T ≤ (∑ i : Fin n, (1 - ‖X i.castSucc i.castSucc‖ ^ 2) / w i) +
      ∑ i : Fin n, w i * (1 - ‖X i.succ i.succ‖ ^ 2) := by
  obtain ⟨u,v,hu,hv,huv⟩ := residuals h.1 h.2.1
  let f := fun i : Fin n => ∑ j, conj (T i.castSucc j) • v j
  have he := weighted_tail h.2.2.2.1 h.2.2.2.2 v w hw hm
  simp only [hv] at he
  rw [value, trace_row huv h.2.2.2.2]
  calc
    _ ≤ 2 * ∑ i : Fin n, ‖⟪u i.castSucc, f i⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ ≤ ∑ i : Fin n, ((1 - ‖X i.castSucc i.castSucc‖^2) / w i + w i * ‖f i‖^2) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by simpa only [hu] using young (u i.castSucc) (f i) (hw i)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add le_rfl he

lemma quadratic_bound {d : Vec n} (h : admissible A X T) (hd : ∀ i, 0 < d i)
    (hc : ∀ i, neighbors d i ≤ 2 * d i) :
    2 * value X T ≤ ∑ i, neighbors d i / d i * (1 - ‖X i i‖^2) :=
  (majorize h _ (ratio_pos hd) (ratio_mono hd hc)).trans_eq
    (collect hd (fun i => 1 - ‖X i i‖^2))

lemma coarse (h : admissible A X T) : value X T ≤ (n : ℝ) := by
  have b := majorize h (fun _ => 1) (fun _ => by norm_num) (monotone_const)
  simp only [div_one, one_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at b
  have h1 : 0 ≤ ∑ i : Fin n, ‖X i.castSucc i.castSucc‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin n, ‖X i.succ i.succ‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma maximal_trace (h : admissible ((n : ℝ) + 1) X T) : value X T ≤ 0 := by
  obtain ⟨u,_,hu,_,_⟩ := residuals h.1 h.2.1
  have hn (i : V n) : 0 ≤ 1 - ‖X i i‖ := by
    nlinarith [hu i, sq_nonneg ‖u i‖]
  have ht : ∑ i, (1 - ‖X i i‖) = 0 := by
    refine le_antisymm ?_ (sum_nonneg (fun i _ => hn i))
    rw [sum_sub_distrib, sub_nonpos]
    simpa [V] using trace_le h
  have hv (i : V n) : ‖X i i‖ = 1 :=
    (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp ht i (mem_univ i))).symm
  have b := majorize h (fun _ => 1) (fun _ => by norm_num) (monotone_const)
  simp [hv] at b
  linarith

end Wiener
