import AstraLive.GrowthCutRatio

noncomputable section
namespace NonnegativeControl.GrowthCut
open Polynomial Set
open scoped ComplexConjugate

def projections (Q : Polynomial ℂ) := Q.roots.toFinset.image Complex.re

lemma projections_card (Q : Polynomial ℂ) : (projections Q).card ≤ Q.natDegree :=
  Finset.card_image_le.trans (Q.roots.toFinset_card_le.trans Q.card_roots')

lemma projection_of_root {Q : Polynomial ℂ} {z : ℂ} (hz : z ∈ Q.roots) :
    z.re ∈ projections Q :=
  Finset.mem_image_of_mem _ (Multiset.mem_toFinset.mpr hz)

def squared (Q : Polynomial ℂ) := Q * Q.map (starRingEnd ℂ)

lemma squared_eval (Q : Polynomial ℂ) (x : ℝ) :
    (squared Q).eval (x:ℂ) = ((‖Q.eval (x:ℂ)‖^2 : ℝ) : ℂ) := by
  have h := Polynomial.eval_map_apply (p := Q) (starRingEnd ℂ) (x:ℂ)
  rw [Complex.conj_ofReal] at h
  rw [squared, eval_mul, h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma squared_degree {Q : Polynomial ℂ} {n : ℕ} (hQ : Q.natDegree ≤ n) :
    (squared Q).natDegree ≤ 2*n := by
  rw [two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add hQ (natDegree_map_le.trans hQ))

def diff (c : ℝ) (Q U : Polynomial ℂ) := squared Q - C ((c^2:ℝ):ℂ) * squared U

lemma diff_degree {Q U : Polynomial ℂ} {n : ℕ} (hQ : Q.natDegree ≤ n) (hU : U.natDegree ≤ n)
    (c : ℝ) : (diff c Q U).natDegree ≤ 2*n :=
  (natDegree_sub_le _ _).trans
    (max_le (squared_degree hQ) ((natDegree_C_mul_le _ _).trans (squared_degree hU)))

lemma diff_zero (c : ℝ) (Q U : Polynomial ℂ) (x : ℝ) :
    (diff c Q U).eval (x:ℂ) = 0 ↔ ‖Q.eval (x:ℂ)‖^2 = (c * ‖U.eval (x:ℂ)‖)^2 := by
  rw [diff, eval_sub, eval_mul, eval_C, squared_eval, squared_eval, sub_eq_zero, mul_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj]

lemma same_le {P : ℂ → Polynomial ℂ} {c : ℝ} {z w : ℂ} (he : z.re = w.re) (x : ℝ) :
    c * weightAt P w x ≤ weightAt P z x ↔
    c * ‖(P w).eval (x:ℂ)‖ ≤ ‖(P z).eval (x:ℂ)‖ := by
  rw [weightAt, weightAt, he, mul_left_comm, mul_le_mul_iff_right₀ (Real.exp_pos _)]

lemma const_cmp {P : ℂ → Polynomial ℂ} {c : ℝ} {z w : ℂ} {a b x y : ℝ}
    (he : z.re = w.re) (hf : ∀ t ∈ projections (diff c (P z) (P w)), t ∉ Icc a b)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (h : c * weightAt P w x ≤ weightAt P z x) :
    c * weightAt P w y ≤ weightAt P z y := by
  rw [same_le he] at h ⊢
  by_contra! hn
  have hne : diff c (P z) (P w) ≠ 0 := by
    intro heq
    have hp := (norm_nonneg _).trans hn.le
    have hs := (sq_lt_sq₀ (norm_nonneg _) hp).mpr hn
    exact hs.ne ((diff_zero _ _ _ _).mp (by rw [heq, eval_zero]))
  have hcont (u : ℂ) : Continuous (fun r : ℝ => ‖(P u).eval (r:ℂ)‖) :=
    ((P u).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨t,ht,ht'⟩ := isPreconnected_Icc.intermediate_value₂ hx hy
    (continuous_const.mul (hcont w)).continuousOn (hcont z).continuousOn h hn.le
  have hroot : (t:ℂ) ∈ (diff c (P z) (P w)).roots := by
    apply (mem_roots hne).mpr
    exact (diff_zero _ _ _ _).mpr (congrArg (fun r : ℝ => r^2) ht'.symm)
  exact hf t (projection_of_root hroot) ht

end NonnegativeControl.GrowthCut
