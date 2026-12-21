import AstraLive.Identities
import AstraLive.Delete
import AstraLive.Contract
import Mathlib.Tactic.Linarith

noncomputable section
open Finset
namespace Vacancy

section

variable {α Ω : Type*} [DecidableEq α] [Fintype Ω] {B : ℕ}

private theorem factor_range (r : Row α Ω B) (i : α) :
    0 ≤ 1 - r.hitProb i / 2 ∧ 1 - r.hitProb i / 2 ≤ 1 := by
  have h0 : 0 ≤ r.hitProb i := sum_nonneg fun a _ => r.nonneg a
  have h1 : r.hitProb i ≤ 1 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => r.nonneg a)) r.total
  constructor <;> linarith

private theorem bound_range (rs : List (Row α Ω B)) (i : α) :
    0 ≤ bound i rs ∧ bound i rs ≤ 1 := by
  induction rs with
  | nil => simp [bound]
  | cons r rs ih =>
    rw [show bound i (r :: rs) = (1 - r.hitProb i / 2) * bound i rs by simp [bound]]
    exact ⟨mul_nonneg (factor_range r i).1 ih.1,
      (mul_le_of_le_one_left ih.1 (factor_range r i).2).trans ih.2⟩

private theorem push_row (w : α → ℂ) (r : Row α Ω B) (xs ys : List (Row α Ω B))
    (J : Finset α) : Z w (r :: (xs ++ ys)) J = Z w (xs ++ r :: ys) J := by
  induction xs generalizing J with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, swap_Z, List.cons_append, Z, Z]
    exact sum_congr rfl fun a _ => congrArg (fun z => (x.p a : ℂ) * z) (ih _)

private theorem impose (w : α → ℂ) (J : Finset α) (i : α)
    (one : ∀ (r : Row α Ω B) rs,
      ‖Z w (r.ban i :: rs) J‖ ≤ (1 - r.hitProb i / 2) * ‖Z w (r :: rs) J‖)
    (xs ys : List (Row α Ω B)) :
    ‖Z w (xs.map (Row.ban i) ++ ys) J‖ ≤ bound i xs * ‖Z w (xs ++ ys) J‖ := by
  induction xs generalizing ys with
  | nil => simp [bound]
  | cons r xs ih =>
    rw [List.map_cons, List.cons_append, List.cons_append,
      show bound i (r :: xs) = (1 - r.hitProb i / 2) * bound i xs by simp [bound]]
    apply (one r _).trans
    rw [mul_assoc, push_row w r, push_row w r xs]
    exact mul_le_mul_of_nonneg_left (ih (r :: ys)) (factor_range r i).1

private theorem all_rows (hB : 1 ≤ B) (w : α → ℂ)
    (hw : ∀ i, ‖w i‖ ≤ 1 / (100 * (B : ℝ))) (J : Finset α) :
    ∀ (rs : List (Row α Ω B)) (i : α),
      ‖Z w (rs.map (Row.ban i)) J‖ ≤ bound i rs * ‖Z w rs J‖ := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have remove (rs : List (Row α Ω B)) (T : Finset α) (hT : T ⊆ J) (j : α) (hj : j ∈ T) :
        ‖Z w rs T - Z w rs (T.erase j)‖ ≤
          1 / (100 * (B : ℝ)) * ‖Z w rs (T.erase j)‖ := by
      have sub : T.erase j ⊂ J :=
        ⟨Subset.trans (erase_subset _ _) hT, fun h => notMem_erase _ _ (h (hT hj))⟩
      have h := insert_Z w j rs (T.erase j) (notMem_erase _ _)
      rw [insert_erase hj] at h
      rw [h, add_sub_cancel_left, norm_mul]
      apply mul_le_mul (hw j) _ (norm_nonneg _) ((norm_nonneg _).trans (hw j))
      exact (ih _ sub rs j).trans
        (mul_le_of_le_one_left (norm_nonneg _) (bound_range rs j).2)
    intro rs i
    have one (r : Row α Ω B) (ys : List (Row α Ω B)) :
        ‖Z w (r.ban i :: ys) J‖ ≤ (1 - r.hitProb i / 2) * ‖Z w (r :: ys) J‖ := by
      let H := univ.filter (fun a => i ∈ r.hit a)
      have close (a : Ω) := deletion hB (Z w ys) J (r.hit a) (r.small a) (remove ys)
      have hr := remove_hit r.p (fun a => Z w ys (J \ r.hit a)) H (Z w ys J)
        r.nonneg r.total close
      simpa [Z, Row.ban, Row.hitProb, H, apply_ite] using hr
    simpa using impose w J i one rs []

end

theorem zero_free {α Ω : Type*} [DecidableEq α] [Fintype Ω] {B : ℕ} (hB : 1 ≤ B)
    (w : α → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1 / (100 * (B : ℝ)))
    (rs : List (Row α Ω B)) (hp : ∀ r ∈ rs, ∑ a, r.p a = 1) (J : Finset α) :
    Z w rs J ≠ 0 ∧ ∀ i ∉ J,
      ‖Z w (rs.map (Row.ban i)) J / Z w rs J‖ ≤ bound i rs := by
  have small : 1 / (100 * (B : ℝ)) < 1 := by
    have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 100 * B)]
    linarith
  have nz (S : Finset α) : Z w rs S ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => rw [empty_Z w rs hp]; exact one_ne_zero
    | @insert i S hi ih =>
      have hb := (all_rows hB w hw S rs i).trans
        (mul_le_of_le_one_left (norm_nonneg _) (bound_range rs i).2)
      have strict : ‖w i * Z w (rs.map (Row.ban i)) S‖ < ‖Z w rs S‖ := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
          (mul_lt_of_lt_one_left (norm_pos_iff.mpr ih) ((hw i).trans_lt small))
      rw [insert_Z w i rs S hi]
      intro bad
      rw [eq_neg_of_add_eq_zero_right bad, norm_neg] at strict
      exact (lt_irrefl _ strict)
  refine ⟨nz J, fun i _ => ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (nz J))]
  exact all_rows hB w hw J rs i

end Vacancy
