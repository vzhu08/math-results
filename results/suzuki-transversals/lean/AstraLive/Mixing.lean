import AstraLive.Suzuki

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- The indicator centered at its mean, scaled by the number of vertices. -/
private def mixCenter {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (u : α) : ℝ :=
  (if u ∈ S then (Fintype.card α : ℝ) else 0) - S.card

private lemma mixSum {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ u, mixCenter S u) = 0 := by
  unfold mixCenter
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  ring

private lemma mixNorm {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ u, mixCenter S u ^ 2) =
      (Fintype.card α : ℝ) * S.card * ((Fintype.card α : ℝ) - S.card) := by
  let N : ℝ := Fintype.card α
  let b : ℝ := S.card
  calc
    _ = ∑ u, ((if u ∈ S then N ^ 2 - 2 * N * b else 0) + b ^ 2) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ S
      · simp [mixCenter, hu, N, b]
        ring
      · simp [mixCenter, hu, b]
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
        sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      dsimp only [N, b]
      ring

private lemma mixPair {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    (f : α → ℝ) (hf : (∑ u, f u) = 0) :
    (∑ u, mixCenter S u * f u) = (Fintype.card α : ℝ) * ∑ u ∈ S, f u := by
  unfold mixCenter
  simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul]
  rw [← mul_sum, hf, mul_zero, sub_zero, ← sum_filter, filter_mem_eq_inter,
    univ_inter, ← mul_sum]

private lemma mixGraphSum (θ : ℕ) (c : F) (w : F × F → ℝ) (hw : ∑ u, w u = 0) :
    (∑ u, graphOp θ c w u) = 0 := by
  have hs (t d : F) : (∑ u, w (nbr θ d u t)) = 0 := by
    -- Recover the old first coordinate before undoing the second-coordinate shift.
    let e : Equiv.Perm (F × F) :=
      { toFun := fun u => nbr θ d u t
        invFun := fun v => (v.1 + t, v.2 + shift θ d (v.1 + t) t)
        left_inv := by rintro ⟨x,y⟩; simp [nbr, CharTwo.add_cancel_right]
        right_inv := by rintro ⟨x,y⟩; simp [nbr, CharTwo.add_cancel_right] }
    exact (Equiv.sum_comp e w).trans hw
  unfold graphOp
  rw [sum_comm]
  refine sum_eq_zero fun t _ => ?_
  rw [sum_add_distrib, hs, hs, add_zero]

omit [CharP F 2] in
private lemma mixAway (θ : ℕ) (c : F) (Z : Finset (F × F)) (u : F × F)
    (h : ∀ t : F, t ≠ 0 → nbr θ c u t ∉ Z ∧ nbr θ (c+1) u t ∉ Z) :
    graphOp θ c (mixCenter Z) u = ((Fintype.card F : ℝ) - 1) * (-2 * Z.card) := by
  calc
    _ = ∑ _t ∈ univ.erase (0 : F), (-2 * (Z.card : ℝ)) := by
      unfold graphOp
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨h1, h2⟩ := h t (mem_erase.mp ht).1
      simp [mixCenter, h1, h2]
      ring
    _ = _ := by
      have hc : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (0 : F)), card_univ,
        Nat.cast_sub hc, Nat.cast_one]

/-- The two strict size conditions imply (N-b)(N-e) < 4be. -/
private lemma mixImpossible (N b e k : ℝ) (hk : 0 < k) (hb : b ≤ N) (he : e ≤ N)
    (hy : N < 2 * b + e) (hz : N < b + 2 * e)
    (hcs : (N * (b * (k * (-2 * e)))) ^ 2 ≤
      N * b * (N-b) * (k ^ 2 * (N * e * (N-e)))) : False := by
  have hb0 : 0 < b := by linarith only [he, hy]
  have he0 : 0 < e := by linarith only [hb, hz]
  have hn : 0 < N := hb0.trans_le hb
  have hlt : (N-b) * (N-e) < (2 * e) * (2 * b) := by
    calc
      _ ≤ (2 * e) * (N-e) :=
        mul_le_mul_of_nonneg_right (by linarith only [hz]) (sub_nonneg.mpr he)
      _ < _ := mul_lt_mul_of_pos_left (by linarith only [hy]) (mul_pos (by norm_num) he0)
  have hp : 0 < N ^ 2 * k ^ 2 * b * e :=
    mul_pos (mul_pos (mul_pos (sq_pos_of_pos hn) (sq_pos_of_pos hk)) hb0) he0
  linarith only [hcs, mul_lt_mul_of_pos_left hlt hp]

theorem mixing (θ : ℕ) (hq : 8 ≤ Fintype.card F)
    (bound : ∀ (c : F) (w : F × F → ℝ), (∑ u, w u) = 0 →
      (∑ u, (graphOp θ c w u)^2) ≤
      ((Fintype.card F : ℝ)-1)^2 * ∑ u, w u ^ 2) :
    Cross F θ := by
  intro c Y Z hy hz
  by_contra h
  have haway : (∑ u ∈ Y, graphOp θ c (mixCenter Z) u) =
      (Y.card : ℝ) * (((Fintype.card F : ℝ)-1) * (-2 * Z.card)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun u hu => mixAway θ c Z u ?_
    intro t ht
    exact ⟨fun hx => h ⟨u, hu, t, ht, Or.inl hx⟩, fun hx => h ⟨u, hu, t, ht, Or.inr hx⟩⟩
  have hcs := (sum_mul_sq_le_sq_mul_sq univ (mixCenter Y) (graphOp θ c (mixCenter Z))).trans
    (mul_le_mul_of_nonneg_left (bound c (mixCenter Z) (mixSum Z))
      (sum_nonneg fun _ _ => sq_nonneg _))
  rw [mixPair Y _ (mixGraphSum θ c _ (mixSum Z)), haway, mixNorm, mixNorm] at hcs
  refine mixImpossible _ _ _ _ ?_ ?_ ?_ ?_ ?_ hcs
  · have hq' : (8 : ℝ) ≤ Fintype.card F := by exact_mod_cast hq
    linarith only [hq']
  · exact_mod_cast card_le_univ Y
  · exact_mod_cast card_le_univ Z
  · rw [Fintype.card_prod, ← pow_two]
    exact_mod_cast hy
  · rw [Fintype.card_prod, ← pow_two]
    exact_mod_cast hz

end SuzukiTransversal
