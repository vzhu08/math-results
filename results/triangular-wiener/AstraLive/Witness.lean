import AstraLive.Defs

/-! A real two-state recursion realizes all adjacent defects at once. -/
noncomputable section
open Matrix Finset ComplexConjugate

namespace Wiener
variable {n : ℕ} {A : ℝ} {t d : Vec n}

lemma shift_edge (i : Fin n) (j : V n) :
    shift n i.castSucc j = if i.succ = j then 1 else 0 := by
  simp [shift, Fin.ext_iff]

lemma shift_last (j : V n) : shift n (Fin.last n) j = 0 := by
  simp [shift, show n + 1 ≠ j.val from (Nat.ne_of_lt j.isLt).symm]

lemma shift_ok (n : ℕ) : contract (shift n) ∧ ∀ i j, j ≤ i → shift n i j = 0 := by
  constructor
  · intro x
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun i => ‖x i‖ ^ 2)]
    simp [Matrix.mulVec, dotProduct, shift_edge, shift_last]
  · intro i j h
    have he : i.val + 1 ≠ j.val := (Nat.lt_succ_of_le (show j.val ≤ i.val from h)).ne'
    simp [shift, he]

private def st (t d : Vec n) : V n → V n → ℂ :=
  Fin.reverseInduction (motive := fun _ => V n → ℂ)
    (fun j => if Fin.last n = j then d (Fin.last n) else 0)
    (fun i r j => (if i.castSucc = j then (d i.castSucc : ℂ) else 0) - t i.castSucc * r j)

private def nxt (t d : Vec n) : V n → V n → ℂ :=
  Fin.lastCases (motive := fun _ => V n → ℂ) 0 (fun k => st t d k.succ)

private lemma st_eq (i j : V n) :
    st t d i j = (if i = j then (d i : ℂ) else 0) - t i * nxt t d i j := by
  induction i using Fin.lastCases with
  | last => simp [st, nxt]
  | cast k => simp [st, nxt]

private lemma st_lower (i j : V n) (h : j < i) : st t d i j = 0 := by
  induction i using Fin.reverseInduction with
  | last => simp [st, h.ne']
  | cast i ih =>
    rw [st_eq]
    simp [nxt, h.ne', ih (lt_trans h Fin.castSucc_lt_succ)]

private lemma nxt_lower (i j : V n) (h : j ≤ i) : nxt t d i j = 0 := by
  induction i using Fin.lastCases with
  | last => simp [nxt]
  | cast k =>
    simp only [nxt, Fin.lastCases_castSucc]
    exact st_lower _ _ (lt_of_le_of_lt h Fin.castSucc_lt_succ)

def model (t d : Vec n) : Mat n :=
  Matrix.of fun i j => (if i = j then (t i : ℂ) else 0) + d i * nxt t d i j

lemma model_diag (i : V n) : model t d i i = (t i : ℂ) := by
  simp [model, nxt_lower i i le_rfl]

lemma model_edge (i : Fin n) : model t d i.castSucc i.succ = (↑(d i.castSucc * d i.succ) : ℂ) := by
  have hh : st t d i.succ i.succ = (d i.succ : ℂ) := by
    rw [st_eq, nxt_lower _ _ le_rfl]; simp
  simp [model, nxt, hh, (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne]

private lemma rotation (a b : ℝ) (x y : ℂ) (h : a^2 + b^2 = 1) :
    ‖(a : ℂ)*x + b*y‖ ^ 2 + ‖(b : ℂ)*x - a*y‖ ^ 2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination (x.re^2 + x.im^2 + y.re^2 + y.im^2) * h

lemma model_contract (h : profile A t d) : contract (model t d) := by
  intro x
  let f := fun i => ‖st t d i ⬝ᵥ x‖ ^ 2
  let g := fun i => ‖nxt t d i ⬝ᵥ x‖ ^ 2
  have localEq (i : V n) :
      ‖(model t d *ᵥ x) i‖^2 + f i = ‖x i‖^2 + g i := by
    have he : (model t d *ᵥ x) i = t i * x i + d i * (nxt t d i ⬝ᵥ x) := by
      simp [mulVec, dotProduct, model, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    have hs : st t d i ⬝ᵥ x = d i * x i - t i * (nxt t d i ⬝ᵥ x) := by
      simp only [dotProduct, st_eq, sub_mul, sum_sub_distrib, mul_assoc, mul_sum]
      simp
    dsimp only [f, g]
    rw [he, hs]
    exact rotation _ _ _ _ (h.2 i).2.2
  have tot := sum_congr (s₁ := univ) rfl (fun i _ => localEq i)
  rw [sum_add_distrib, sum_add_distrib, Fin.sum_univ_succ f, Fin.sum_univ_castSucc g] at tot
  have eg : g (Fin.last n) = 0 := by simp [g, nxt]
  have es : ∑ i : Fin n, g i.castSucc = ∑ i : Fin n, f i.succ := by simp [g, f, nxt]
  rw [es, eg] at tot
  have hf : 0 ≤ f 0 := sq_nonneg _
  linarith

theorem attain (h : profile A t d) :
    admissible A (model t d) (shift n) ∧ value (model t d) (shift n) = path d := by
  have ha : 0 ≤ A := h.1 ▸ sum_nonneg (s := univ) (fun i _ => (h.2 i).1)
  have hp : 0 ≤ path d := sum_nonneg fun i _ => mul_nonneg (h.2 _).2.1 (h.2 _).2.1
  refine ⟨⟨model_contract h, ?_, ?_, (shift_ok n).1, (shift_ok n).2⟩, ?_⟩
  · intro i j hj
    simp [model, hj.ne', nxt_lower i j hj.le]
  · simp [trace, model_diag, ← Complex.ofReal_sum, h.1, Real.norm_of_nonneg ha]
  · unfold value
    rw [trace, Fin.sum_univ_castSucc]
    simp [diag_apply, Matrix.mul_apply, conjTranspose_apply, shift_edge, shift_last,
      model_edge, -Complex.ofReal_mul, ← Complex.ofReal_sum]
    exact abs_of_nonneg hp

end Wiener
