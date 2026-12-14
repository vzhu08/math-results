import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Finset Function

namespace StoppedChain

set_option maxHeartbeats 1300000 in
theorem potential (d : ℕ) (Q : Fin d → Fin d → ℝ) (γ u a : ℝ)
    (b H : ℝ → ℝ) (hγ : 0 < γ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hQ : ∀ i j, 0 ≤ Q i j) (hrow : ∀ i, (∑ j, Q i j) ≤ 1)
    (spectral : ∀ x : Fin d → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
      ∃ i, 0 < x i ∧ (∑ j, Q i j * x j) ≤ (1 - γ) * x i)
    (hb : MonotoneOn b (Set.Icc 0 u)) (hH : MonotoneOn H (Set.Icc 0 u))
    (hrel : ∀ t ∈ Set.Icc 0 u, 0 ≤ H t ∧ H t ≤ t ∧ b t = γ * (t - H t))
    (hbelow : a < H^[d] u) :
    ∃ v : Fin d → ℝ, ∀ i, v i ∈ Set.Icc 0 u ∧
      v i - b (v i) = a * (1 - ∑ j, Q i j) + ∑ j, Q i j * v j := by
  classical
  let _ : Fact ((0 : ℝ) ≤ u) := ⟨hu⟩
  let T : (Fin d → Set.Icc (0 : ℝ) u) →o (Fin d → Set.Icc (0 : ℝ) u) :=
    { toFun := fun w i =>
        ⟨min u (a * (1 - ∑ j, Q i j) + (∑ j, Q i j * (w j).val) + b (w i).val), by
          have hb0 : 0 ≤ b (w i).val := by
            obtain ⟨_,hl,hr⟩ := hrel _ (w i).property
            rw [hr]
            exact mul_nonneg hγ.le (sub_nonneg.mpr hl)
          exact ⟨le_min hu (add_nonneg (add_nonneg
            (mul_nonneg ha (sub_nonneg.mpr (hrow i)))
            (sum_nonneg fun j _ => mul_nonneg (hQ i j) (w j).property.1)) hb0),
            min_le_left _ _⟩⟩
      monotone' := by
        intro w w' hw i
        change min u (a * (1 - ∑ j, Q i j) + (∑ j, Q i j * (w j).val) + b (w i).val) ≤
          min u (a * (1 - ∑ j, Q i j) + (∑ j, Q i j * (w' j).val) + b (w' i).val)
        exact min_le_min le_rfl (add_le_add (add_le_add le_rfl
          (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
            (show (w j).val ≤ (w' j).val from hw j) (hQ i j)))
          (hb (w i).property (w' i).property (hw i))) }
  let v : Fin d → ℝ := fun i => (T.lfp i).val
  have hv (i) : v i ∈ Set.Icc 0 u := (T.lfp i).property
  have heq (i) : v i = min u (a * (1 - ∑ j, Q i j) +
      (∑ j, Q i j * v j) + b (v i)) :=
    congrArg (fun w => (w i).val) T.map_lfp.symm
  have hlt (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 u) (ht' : a < H^[k] t) : a < t := by
    induction k generalizing t with
    | zero => exact ht'
    | succ k ih =>
      rw [iterate_succ_apply] at ht'
      obtain ⟨h0,h1,_⟩ := hrel _ ht
      exact (ih (H t) ⟨h0, h1.trans ht.2⟩ ht').trans_le h1
  let below (t : ℝ) := univ.filter (fun i => v i < t)
  have step (t : ℝ) (ht : t ∈ Set.Icc 0 u) (hat : a < H t)
      (hex : ∃ j, t ≤ v j) : (below (H t)).card < (below t).card := by
    have hHt := (hrel t ht).2.1
    have hs : below (H t) ⊆ below t := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans_le hHt⟩
    apply card_lt_card
    rw [ssubset_iff_of_subset hs]
    by_contra hbad
    let s := insert a ((below t).image v)
    have has : a ∈ s := mem_insert_self _ _
    have hne : s.Nonempty := ⟨a, has⟩
    let c := s.max' hne
    have hac : a ≤ c := le_max' s a has
    have hct : c < H t := by
      apply (max'_lt_iff s hne).mpr
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hat
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        have hi' : i ∈ below (H t) := by
          by_contra h
          exact hbad ⟨i,hi,h⟩
        exact (mem_filter.mp hi').2
    let x (i) := max (v i - c) 0
    obtain ⟨j,hj⟩ := hex
    have hxj : 0 < x j := lt_of_lt_of_le
      (sub_pos.mpr ((hct.trans_le hHt).trans_le hj)) (le_max_left _ _)
    obtain ⟨i,hi,hsp⟩ := spectral x (fun _ => le_max_right _ _) ⟨j,hxj⟩
    have hci : c < v i := by
      by_contra! h
      exact hi.not_ge (max_le (sub_nonpos.mpr h) le_rfl)
    have hti : t ≤ v i := by
      by_contra! h
      have hmem : v i ∈ s := mem_insert_of_mem (mem_image_of_mem v
        (show i ∈ below t from mem_filter.mpr ⟨mem_univ _, h⟩))
      exact hci.not_ge (le_max' s (v i) hmem)
    have hsum : (∑ j, Q i j * v j) - (∑ j, Q i j) * c ≤ ∑ j, Q i j * x j := by
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_le_sum
      intro l _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hQ _ _)
    have hvi := (heq i).le.trans (min_le_right _ _)
    have hbi := (hrel _ (hv i)).2.2
    have hgc := mul_lt_mul_of_pos_left (hct.trans_le (hH ht (hv i) hti)) hγ
    have hrow' := mul_le_mul_of_nonneg_right hac (sub_nonneg.mpr (hrow i))
    rw [show x i = v i - c from max_eq_left (sub_nonneg.mpr hci.le)] at hsp
    nlinarith only [hsp, hsum, hvi, hbi, hgc, hrow']
  have count (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc 0 u) (hat : a < H^[k] t)
      (hex : ∃ j, t ≤ v j) : k ≤ (below t).card := by
    induction k generalizing t with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [iterate_succ_apply] at hat
      obtain ⟨h0,h1,_⟩ := hrel _ ht
      have hHt : H t ∈ Set.Icc 0 u := ⟨h0,h1.trans ht.2⟩
      obtain ⟨j,hj⟩ := hex
      exact Nat.succ_le_of_lt ((ih (H t) hHt hat ⟨j,h1.trans hj⟩).trans_lt
        (step t ht (hlt k _ hHt hat) ⟨j,hj⟩))
  refine ⟨v, fun i => ⟨hv i, ?_⟩⟩
  have hi : v i < u := by
    by_contra! h
    have hp := count d u ⟨hu,le_rfl⟩ hbelow ⟨i,h⟩
    have hs : below u ⊂ univ := by
      rw [ssubset_iff_of_subset (subset_univ _)]
      exact ⟨i,mem_univ _,fun hi => h.not_gt (mem_filter.mp hi).2⟩
    have hh := card_lt_card hs
    rw [card_univ, Fintype.card_fin] at hh
    exact hh.not_ge hp
  have h := heq i
  rcases le_total u (a * (1 - ∑ j, Q i j) + (∑ j, Q i j * v j) + b (v i)) with h₁|h₁
  · rw [min_eq_left h₁] at h
    exact (hi.ne h).elim
  · rw [min_eq_right h₁] at h
    linarith

end StoppedChain

namespace WindowEnergy

set_option maxHeartbeats 800000 in
theorem interval (n : ℕ) (x : ℕ → ℝ) (h0 : x 0 = 0) (hn : x n = 0) :
    8 * ∑ i ∈ range n, x i ^ 2 ≤
      (n : ℝ)^2 * ∑ i ∈ range n, (x (i+1) - x i)^2 := by
  let g (i : ℕ) : ℝ := i * ((n : ℝ) - i)
  let a (i : ℕ) := x i / g i
  let b (i : ℕ) := ((n : ℝ) - 2*i + 1) * g i * a i ^ 2
  have hx (i : ℕ) (hi : i ≤ n) : x i = g i * a i := by
    by_cases hz : i = 0
    · subst i
      simp [g, h0]
    by_cases he : i = n
    · subst i
      simp [g, hn]
    have hpos : 0 < g i := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hz)
      (sub_pos.mpr (by exact_mod_cast lt_of_le_of_ne hi he))
    exact (mul_div_cancel₀ (x i) hpos.ne').symm
  have hg (i : ℕ) (hi : i ≤ n) : 0 ≤ g i :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hi))
  have edge (i : ℕ) (hi : i ∈ range n) :
      8 * x i ^ 2 + (n : ℝ)^2 * (b (i+1) - b i) ≤
        (n : ℝ)^2 * (x (i+1) - x i)^2 := by
    have hit := mem_range.mp hi
    have hgi := hg i hit.le
    have hgj := hg (i+1) hit
    have eq : (x (i+1) - x i)^2 = b (i+1) - b i + 2*g i*a i^2 +
        g i*g (i+1)*(a (i+1) - a i)^2 := by
      rw [hx i hit.le, hx (i+1) hit]
      dsimp only [b, g]
      push_cast
      ring
    have hmax : 4*g i ≤ (n : ℝ)^2 := by
      dsimp only [g]
      nlinarith [sq_nonneg ((n : ℝ)-2*i)]
    rw [eq, hx i hit.le]
    have h₁ := mul_le_mul_of_nonneg_right hmax
      (mul_nonneg hgi (sq_nonneg (a i)))
    have h₂ := mul_nonneg (sq_nonneg (n : ℝ))
      (mul_nonneg (mul_nonneg hgi hgj) (sq_nonneg (a (i+1) - a i)))
    linarith only [h₁,h₂]
  have hs := sum_le_sum edge
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub, ← mul_sum] at hs
  simpa [b, g] using hs

end WindowEnergy
