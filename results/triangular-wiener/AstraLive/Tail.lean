import AstraLive.Defs

/-! Strict triangularity gives a contraction on every tail. Monotone
weights turn these tail inequalities into one estimate. -/
open Finset Matrix ComplexConjugate
namespace Wiener
variable {n : ℕ}

theorem weighted_tail {ι : Type} [Fintype ι] {T : Mat n}
    (hT : contract T) (h0 : ∀ i j, j ≤ i → T i j = 0)
    (v : V n → EuclideanSpace ℂ ι)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hm : Monotone w) :
    ∑ i : Fin n, w i * ‖∑ j, (conj (T i.castSucc j)) • v j‖ ^ 2 ≤
      ∑ i : Fin n, w i * ‖v i.succ‖ ^ 2 := by
  classical
  let act (u : V n → EuclideanSpace ℂ ι) (i : V n) : EuclideanSpace ℂ ι :=
    ∑ j, conj (T i j) • u j
  have hact (u : V n → EuclideanSpace ℂ ι) :
      (∑ i, ‖act u i‖ ^ 2) ≤ ∑ j, ‖u j‖ ^ 2 := by
    have hcoord (a : ι) :
        (∑ i, ‖act u i a‖ ^ 2) ≤ ∑ j, ‖u j a‖ ^ 2 := by
      let ev : EuclideanSpace ℂ ι →+ ℂ :=
        { toFun := fun x => x a
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have heval (i : V n) :
          act u i a = conj ((T *ᵥ (fun j => conj (u j a))) i) := by
        change ev (∑ j, conj (T i j) • u j) =
          conj (∑ j, T i j * conj (u j a))
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        change conj (T i j) * u j a = conj (T i j * conj (u j a))
        simp
      simpa only [heval, Complex.norm_conj] using hT (fun j => conj (u j a))
    simp only [EuclideanSpace.norm_sq_eq]
    calc
      _ = ∑ a : ι, ∑ i : V n, ‖act u i a‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ a : ι, ∑ j : V n, ‖u j a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hcoord a
      _ = _ := Finset.sum_comm
  let f (i : Fin n) : ℝ := ‖act v i.castSucc‖ ^ 2
  let g (i : Fin n) : ℝ := ‖v i.succ‖ ^ 2
  have htail (k : Fin n) :
      (∑ i : Fin n, if k ≤ i then f i else 0) ≤
        ∑ i : Fin n, if k ≤ i then g i else 0 := by
    let u (j : V n) : EuclideanSpace ℂ ι :=
      if k.castSucc < j then v j else 0
    have hrow (i : Fin n) (hi : k ≤ i) :
        act u i.castSucc = act v i.castSucc := by
      dsimp only [act]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hj : k.castSucc < j
      · simp only [u, ite_eq_left hj]
      · have hki : k.castSucc ≤ i.castSucc := hi
        have hz := h0 i.castSucc j ((le_of_not_gt hj).trans hki)
        simp [hz]
    calc
      _ ≤ ∑ i : Fin n, ‖act u i.castSucc‖ ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro i _
        by_cases hi : k ≤ i
        · simp [hi, f, hrow i hi]
        · rw [ite_eq_right hi]
          exact sq_nonneg _
      _ ≤ ∑ i : V n, ‖act u i‖ ^ 2 := by
        rw [Fin.sum_univ_castSucc (fun i : V n => ‖act u i‖ ^ 2)]
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ ∑ j : V n, ‖u j‖ ^ 2 := hact u
      _ = ∑ i : Fin n, if k ≤ i then g i else 0 := by
        have hzero : ‖u 0‖ ^ 2 = 0 := by
          have hk : ¬ k.castSucc < (0 : V n) := Nat.not_lt_zero k.val
          simp [u, hk]
        rw [Fin.sum_univ_succ, hzero, zero_add]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hki : k.castSucc < i.succ ↔ k ≤ i := by
          change k.val < i.val + 1 ↔ k.val ≤ i.val
          exact Nat.lt_succ_iff
        by_cases hi : k ≤ i <;> simp [u, g, hki, hi]
  have hweights : ∀ (m : ℕ) (p a b : Fin m → ℝ),
      (∀ i, 0 ≤ p i) → Monotone p →
      (∀ k : Fin m, (∑ i, if k ≤ i then a i else 0) ≤
        ∑ i, if k ≤ i then b i else 0) →
      (∑ i, p i * a i) ≤ ∑ i, p i * b i := by
    intro m
    induction m with
    | zero =>
      intro p a b _ _ _
      simp
    | succ m ih =>
      intro p a b hp hmono hs
      have hbase (i : Fin (m + 1)) : 0 ≤ i := Nat.zero_le i.val
      have hstep (i j : Fin m) : i.succ ≤ j.succ ↔ i ≤ j := by
        change i.val.succ ≤ j.val.succ ↔ i.val ≤ j.val
        exact Nat.succ_le_succ_iff
      have htot : (∑ i, a i) ≤ ∑ i, b i := by
        simpa only [hbase, ite_true] using hs 0
      let q (i : Fin m) : ℝ := p i.succ - p 0
      have hq (i : Fin m) : 0 ≤ q i :=
        sub_nonneg.mpr (hmono (hbase i.succ))
      have hqm : Monotone q := by
        intro i j hij
        exact sub_le_sub (hmono ((hstep i j).2 hij)) le_rfl
      have hs' (k : Fin m) :
          (∑ i : Fin m, if k ≤ i then a i.succ else 0) ≤
            ∑ i : Fin m, if k ≤ i then b i.succ else 0 := by
        have hk : ¬ k.succ ≤ (0 : Fin (m + 1)) := by
          change ¬ k.val.succ ≤ 0
          simp
        simpa only [Fin.sum_univ_succ, hk, hstep, ite_false, zero_add] using hs k.succ
      have hind := ih q (fun i => a i.succ) (fun i => b i.succ) hq hqm hs'
      have decomp (x : Fin (m + 1) → ℝ) :
          (∑ i, p i * x i) = p 0 * (∑ i, x i) +
            ∑ i : Fin m, q i * x i.succ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ x, mul_add, add_assoc,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine congrArg (fun z : ℝ => p 0 * x 0 + z) ?_
        refine Finset.sum_congr rfl ?_
        intro i _
        dsimp only [q]
        rw [← add_mul, add_comm (p 0), sub_add_cancel]
      rw [decomp a, decomp b]
      exact add_le_add (mul_le_mul_of_nonneg_left htot (hp 0)) hind
  exact hweights n w f g (fun i => (hw i).le) hm htail

end Wiener
