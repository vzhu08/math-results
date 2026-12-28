import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Finset
namespace SpectralGeometry

theorem sum_rays {m : ℕ} (h : Fin m → ℝ) (hp : ∀ i, 0 < h i)
    (hd : ∀ i j, ∀ n k : ℕ, 0 < n → 0 < k →
      (n : ℝ) * h i = (k : ℝ) * h j → i = j)
    (f : ℝ → ℝ) (hs : ∀ l, f l ≠ 0 → ∃ i : Fin m, ∃ n : ℕ, 0 < n ∧ l = (n : ℝ) * h i)
    (hb : ∀ i, ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (∑ n ∈ Icc 1 (⌊T / h i⌋₊ : ℕ), |f ((n : ℝ) * h i)|) ≤ C * Real.exp (T / 2) / T) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (∑' l : ℝ, if l ≤ T then |f l| else (0 : ℝ)) ≤ C * Real.exp (T / 2) / T := by
  classical
  choose C hpC U hpU H using hb
  have hc : 0 ≤ ∑ i, C i := sum_nonneg fun i _ => (hpC i).le
  have hu : 0 ≤ ∑ i, U i := sum_nonneg fun i _ => (hpU i).le
  refine ⟨(∑ i, C i) + 1, by positivity, (∑ i, U i) + 1, by positivity, ?_⟩
  intro T hT
  have ht : 0 < T := by linarith
  let box (i : Fin m) := Icc 1 (⌊T / h i⌋₊ : ℕ)
  let L (i : Fin m) (n : ℕ) := (n : ℝ) * h i
  let nodes (i : Fin m) := (box i).image (L i)
  have disj : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint nodes := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro l hli hlj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hli
    obtain ⟨k, hk, he⟩ := mem_image.mp hlj
    exact hij (hd i j n k (mem_Icc.mp hn).1 (mem_Icc.mp hk).1 he.symm)
  rw [tsum_eq_sum (s := univ.biUnion nodes) (by
    intro l hl
    by_cases hlt : l ≤ T
    · by_cases hz : f l = 0
      · simp [hz]
      obtain ⟨i, n, hn, rfl⟩ := hs l hz
      exact False.elim (hl (mem_biUnion.mpr ⟨i, mem_univ i,
        mem_image.mpr ⟨n, mem_Icc.mpr ⟨hn, Nat.le_floor ((le_div_iff₀ (hp i)).mpr hlt)⟩, rfl⟩⟩))
    simp [hlt]), sum_biUnion disj]
  calc
    _ ≤ ∑ i, (C i * Real.exp (T / 2) / T) := by
      refine sum_le_sum fun i _ => ?_
      have hi : U i ≤ T := (single_le_sum (f := U) (fun j _ => (hpU j).le)
        (mem_univ i)).trans (by linarith)
      have hinj : Function.Injective (L i) := by
        intro n k he
        exact Nat.cast_injective (mul_right_cancel₀ (hp i).ne' he)
      unfold nodes
      rw [sum_image hinj.injOn]
      refine le_trans (sum_le_sum ?_) (H i T hi)
      intro n hn
      split
      · exact le_rfl
      · exact abs_nonneg _
    _ ≤ _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [← div_eq_mul_inv, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.exp_pos _).le) ht.le

end SpectralGeometry
