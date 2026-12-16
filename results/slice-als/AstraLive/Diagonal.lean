import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

namespace SliceALS

open Polynomial (C X eval evalRingHom natDegree)

theorem diagonal {r m : ℕ} (hr : 0 < r) (hm : 2*r ≤ m+1)
    (d : Fin r → ℝ) (t : Fin m → ℝ)
    (hd : Function.Injective d) (ht : Function.Injective t)
    (hsep : ∀ a i, t a ≠ d i) (K : Fin r → Fin r → ℝ)
    (hv : ∀ a, (∑ i, ∑ j, K i j / ((t a - d i) * (t a - d j))) = 0) :
    ∀ i, K i i = 0 := by
  let P (i : Fin r) : Polynomial ℝ :=
    ∏ h ∈ Finset.univ.erase i, (X - C (d h))
  let Q : Polynomial ℝ :=
    ∑ i, ∑ j, C (K i j) * (P i * P j)
  have hPdeg (i : Fin r) : natDegree (P i) ≤ r - 1 := by
    dsimp only [P]
    calc
      _ ≤ ∑ h ∈ Finset.univ.erase i, natDegree (X - C (d h)) := by
        apply Polynomial.natDegree_prod_le
      _ = r - 1 := by
        simp [Polynomial.natDegree_X_sub_C, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hdeg : natDegree Q ≤ (r - 1) + (r - 1) := by
    dsimp only [Q]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    calc
      _ ≤ natDegree (C (K i j)) + natDegree (P i * P j) := by
        apply Polynomial.natDegree_mul_le
      _ = natDegree (P i * P j) := by
        rw [Polynomial.natDegree_C, zero_add]
      _ ≤ natDegree (P i) + natDegree (P j) := by
        apply Polynomial.natDegree_mul_le
      _ ≤ (r - 1) + (r - 1) := Nat.add_le_add (hPdeg i) (hPdeg j)
  let w (x : ℝ) (i : Fin r) : ℝ :=
    ∏ h ∈ Finset.univ.erase i, (x - d h)
  let D (x : ℝ) : ℝ := ∏ h, (x - d h)
  have hQ (x : ℝ) :
      eval x Q = ∑ i, ∑ j, K i j * (w x i * w x j) := by
    have eC (c : ℝ) : evalRingHom x (C c) = c := by
      change eval x (C c) = c
      rw [Polynomial.eval_C]
    have eX : evalRingHom x X = x := by
      change eval x X = x
      rw [Polynomial.eval_X]
    have eP (i : Fin r) : evalRingHom x (P i) = w x i := by
      simp only [P, w, map_prod, map_sub, eX, eC]
    change evalRingHom x Q = _
    simp only [Q, map_sum, map_mul, eC, eP]
  have hD (x : ℝ) (i : Fin r) : (x - d i) * w x i = D x := by
    exact Finset.mul_prod_erase Finset.univ (fun h : Fin r => x - d h)
      (Finset.mem_univ i)
  have heval (a : Fin m) : eval (t a) Q = 0 := by
    have hscale (i j : Fin r) :
        (K i j / ((t a - d i) * (t a - d j))) * (D (t a) * D (t a)) =
          K i j * (w (t a) i * w (t a) j) := by
      have hn : (t a - d i) * (t a - d j) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (hsep a i)) (sub_ne_zero.mpr (hsep a j))
      have hpair :
          ((t a - d i) * (t a - d j)) * (w (t a) i * w (t a) j) =
            D (t a) * D (t a) := by
        rw [mul_mul_mul_comm, hD, hD]
      rw [← hpair, ← mul_assoc, div_mul_cancel₀ _ hn]
    rw [hQ]
    simpa only [Finset.sum_mul, hscale, zero_mul] using
      congrArg (fun z : ℝ => z * (D (t a) * D (t a))) (hv a)
  have hlt : natDegree Q < m := by
    omega
  have hzero : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q ht heval ?_
    simpa using hlt
  intro i
  have hoff (j : Fin r) (hji : j ≠ i) : w (d i) j = 0 := by
    dsimp only [w]
    have hmem : i ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩
    apply Finset.prod_eq_zero hmem
    exact sub_self _
  have hon : w (d i) i ≠ 0 := by
    dsimp only [w]
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hd he).symm)
  have hdiag : eval (d i) Q = K i i * (w (d i) i * w (d i) i) := by
    rw [hQ]
    calc
      _ = ∑ j, K i j * (w (d i) i * w (d i) j) := by
        refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
        intro k _ hki
        apply Finset.sum_eq_zero
        intro j _
        rw [hoff k hki, zero_mul, mul_zero]
      _ = K i i * (w (d i) i * w (d i) i) := by
        refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
        intro j _ hji
        rw [hoff j hji, mul_zero, mul_zero]
  rw [hzero, Polynomial.eval_zero] at hdiag
  exact (mul_eq_zero.mp hdiag.symm).resolve_right (mul_ne_zero hon hon)

end SliceALS
