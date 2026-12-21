import AstraLive.BlockModel
import AstraLive.Outer

open Finset
namespace ReadK.SplitAux

variable {J K A I : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype A] [Fintype I]

theorem avg_diff (μ : Law J A) (f g h : (J → A) → ℝ)
    (hd : ∀ x, |f x - g x| ≤ h x) : |μ.avg f - μ.avg g| ≤ μ.avg h := by
  simp only [Law.avg, ← sum_sub_distrib, ← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  rw [abs_mul, abs_of_nonneg (Steps.weight_nn μ x)]
  exact mul_le_mul_of_nonneg_left (hd x) (Steps.weight_nn μ x)

omit [Fintype K] [DecidableEq K] [Fintype A] in
theorem pgf_bounds (g : I → (K → A) → ℝ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (y : K → A) (hi : ∀ i, g i y = 0 ∨ g i y = 1) :
    0 ≤ pgf g z y ∧ pgf g z y ≤ 1 := by
  have h (i : I) : 0 ≤ 1 - (1-z)*g i y ∧ 1 - (1-z)*g i y ≤ 1 := by
    rcases hi i with h | h <;> simp [h, hz, hz']
  exact ⟨prod_nonneg fun i _ => (h i).1, prod_le_one₀ (fun i _ => (h i).1) (fun i _ => (h i).2)⟩

variable (r : Block J K A I)

theorem rare_hit (δ : ℝ) (i : I) (x : J → A) (y : K → A) :
    r.rare δ i x y = 0 ∨ r.rare δ i x y = 1 := by
  unfold Block.rare
  split
  · exact r.hi i x y
  · exact Or.inl rfl

theorem frequent_hit (τ : ℝ) (i : I) (x : J → A) (y : K → A) :
    r.frequent τ i x y = 0 ∨ r.frequent τ i x y = 1 := by
  unfold Block.frequent
  split
  · exact r.hi i x y
  · exact Or.inl rfl

noncomputable def midCount (δ τ : ℝ) (x : J → A) (y : K → A) :=
  ∑ i, if δ < r.q i x ∧ r.q i x < τ then r.f i x y else 0

theorem avg_mid (δ τ : ℝ) (x : J → A) :
    r.ν.avg (midCount r δ τ x) = ∑ i, if δ < r.q i x ∧ r.q i x < τ then r.q i x else 0 := by
  simp only [Law.avg, midCount, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : δ < r.q i x ∧ r.q i x < τ
  · simp only [ite_eq_left h]
    rfl
  · simp only [ite_eq_right h, mul_zero, sum_const_zero]

/-- A middle hit costs at most one. Without it the two retained factors
multiply to the original generating function on this realization. -/
theorem drop_point (δ τ : ℝ) (hdt : δ < τ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (x : J → A) (y : K → A) :
    |pgf (fun i => r.f i x) z y -
      pgf (fun i => r.frequent τ i x) z y * pgf (fun i => r.rare δ i x) z y| ≤
      midCount r δ τ x y := by
  let cost (i : I) := if δ < r.q i x ∧ r.q i x < τ then r.f i x y else 0
  have hc (i : I) : 0 ≤ cost i := by
    unfold cost
    split
    · rcases r.hi i x y with h | h <;> simp [h]
    · exact le_rfl
  by_cases he : ∃ i, (δ < r.q i x ∧ r.q i x < τ) ∧ r.f i x y = 1
  · obtain ⟨i, hmid, hhit⟩ := he
    have h1 : (1:ℝ) ≤ midCount r δ τ x y := by
      have hi : cost i = 1 := by simp [cost, hmid, hhit]
      exact hi.symm.le.trans (single_le_sum (fun j _ => hc j) (mem_univ i))
    have hp := pgf_bounds (fun i => r.f i x) z hz hz' y (fun i => r.hi i x y)
    have hg := pgf_bounds (fun i => r.frequent τ i x) z hz hz' y
      (fun i => frequent_hit r τ i x y)
    have hh := pgf_bounds (fun i => r.rare δ i x) z hz hz' y (fun i => rare_hit r δ i x y)
    exact le_trans (abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (mul_nonneg hg.1 hh.1)).trans hp.2,
       (sub_le_self _ hp.1).trans ((mul_le_of_le_one_right hg.1 hh.2).trans hg.2)⟩) h1
  · have eq : pgf (fun i => r.f i x) z y =
        pgf (fun i => r.frequent τ i x) z y * pgf (fun i => r.rare δ i x) z y := by
      unfold pgf
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hr : r.q i x ≤ δ
      · simp [Block.frequent, Block.rare, hr, not_le.mpr (hr.trans_lt hdt)]
      · by_cases hf : τ ≤ r.q i x
        · simp [Block.frequent, Block.rare, hr, hf]
        · have hn : r.f i x y = 0 := (r.hi i x y).resolve_right
            (fun h => he ⟨i, ⟨not_le.mp hr, not_le.mp hf⟩, h⟩)
          simp [Block.frequent, Block.rare, hr, hf, hn]
    rw [eq, sub_self, abs_zero]
    exact sum_nonneg fun i _ => hc i

theorem omission (δ τ : ℝ) (hdt : δ < τ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |r.gen r.f z - r.μ.avg (fun x => r.ν.avg (fun y =>
      pgf (fun i => r.frequent τ i x) z y * pgf (fun i => r.rare δ i x) z y))| ≤
      r.middle δ τ := by
  apply avg_diff
  intro x
  rw [← avg_mid r δ τ x]
  exact avg_diff _ _ _ _ (drop_point r δ τ hdt z hz hz' x)

end ReadK.SplitAux
