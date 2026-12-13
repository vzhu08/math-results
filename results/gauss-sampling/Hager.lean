module

public import Hager.Norm
public import Hager.Energy
public import Hager.Extreme

@[expose] public section
noncomputable section
namespace Hager
open Polynomial Finset

variable {n : ℕ} {t w : Fin n → ℝ}

theorem gauss_weights (ht : Function.Injective t) (hb : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1)
    (he : Exact t w (2*n-1)) (j : Fin n) (hj : ∀ i, t i ≤ t j) (i : Fin n) :
    1 - t j ≤ w i := by
  have hwj := extreme_weight ht (fun k => Set.Ioo_subset_Icc_self (hb k)) he j hj
  have hw : ∀ k, 0 < w k := by
    intro k
    have h := mul_pos (lt_of_lt_of_le (sub_pos.mpr (hb j).2) hwj) (magnitude_pos ht hb j)
    rw [← weight_identity ht he k j] at h
    exact pos_of_mul_pos_left h (magnitude_pos ht hb k).le
  rcases le_total 0 (t i) with hi | hi
  · exact hwj.trans (weight_mono ht hb hw he hi (hj i))
  have ht' : Function.Injective (fun a => -t a) := fun _ _ h => ht (neg_injective h)
  have hb' : ∀ a, -t a ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro a
    constructor <;> linarith [(hb a).1, (hb a).2]
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun a => -t a) ⟨j, mem_univ j⟩
  have hk' : ∀ a, -t a ≤ -t k := fun a => hk a (mem_univ a)
  have he' := reflect_exact he
  calc
    _ ≤ 1 - -t k := sub_le_sub_left (opposite_bound ht hw he j hj k) 1
    _ ≤ w k := extreme_weight ht' (fun a => Set.Ioo_subset_Icc_self (hb' a)) he' k hk'
    _ ≤ _ := weight_mono ht' hb' hw he' (neg_nonneg.mpr hi) (hk' i)

/-- Continuous form of the sharp Gauss bound, valid on every subinterval. -/
theorem gauss_bound (ht : Function.Injective t) (hb : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1)
    (he : Exact t w (2*n-1)) (j : Fin n) (hj : ∀ i, t i ≤ t j)
    (p : ℝ[X]) (hp : p.natDegree ≤ n)
    (hv : ∀ i, |p.derivative.eval (t i)| ≤ 1)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb' : b ≤ 1) :
    |p.eval b - p.eval a| ≤ max (b-a) (1+t j) := by
  have hw := gauss_weights ht hb he j hj
  have he' : Exact t w (2*n-2) := fun q h => he q (by omega)
  refine interval_bound ht he' (fun i => (sub_nonneg.mpr (hb j).2.le).trans (hw i))
    ha hab hb' (le_max_left _ _) (fun i => ?_) p hp (Fin.pos j) hv
  exact le_max_of_le_right (by linarith [hw i])

/-- The sharp Hager–Gautschi inequality on the full segment up to the last node. -/
theorem hager_gauss (ht : Function.Injective t) (hb : ∀ i, t i ∈ Set.Ioo (-1 : ℝ) 1)
    (he : Exact t w (2*n-1)) (j : Fin n) (hj : ∀ i, t i ≤ t j)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) (hzero : p.eval (-1) = 0)
    (hv : ∀ i, |p.derivative.eval (t i)| ≤ 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) (t j)) :
    |p.eval x| ≤ 1 + t j := by
  have h := gauss_bound ht hb he j hj p hp hv le_rfl hx.1 (hx.2.trans (hb j).2.le)
  rw [hzero, sub_zero, max_eq_right (by linarith [hx.2] : x - -1 ≤ 1 + t j)] at h
  exact h

/-- The Radau bound of Wang holds throughout the full interval. -/
theorem radau (ht : Function.Injective t) (he : Exact t w (2*n-2)) (hw : ∀ i, 0 ≤ w i)
    (hn : 0 < n) (p : ℝ[X]) (hp : p.natDegree ≤ n) (hzero : p.eval (-1) = 0)
    (hv : ∀ i, |p.derivative.eval (t i)| ≤ 1)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |p.eval x| ≤ 2 := by
  have h := interval_bound ht he hw le_rfl hx.1 hx.2 (D := 2)
    (by linarith [hx.2]) (fun i => sub_le_self _ (hw i)) p hp hn hv
  rwa [hzero, sub_zero] at h

theorem sharp (j : Fin n) (hj : -1 ≤ t j) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ p.eval (-1) = 0 ∧
      (∀ i, |p.derivative.eval (t i)| ≤ 1) ∧ |p.eval (t j)| = 1 + t j := by
  refine ⟨1 + X, (natDegree_add_le _ _).trans ?_, by simp, by simp, ?_⟩
  · simpa using Nat.succ_le_of_lt (Fin.pos j)
  · simp only [eval_add, eval_one, eval_X]
    exact abs_of_nonneg (by linarith)

end Hager

#print axioms Hager.interval_bound
#print axioms Hager.gauss_weights
#print axioms Hager.gauss_bound
#print axioms Hager.hager_gauss
#print axioms Hager.radau
#print axioms Hager.sharp
