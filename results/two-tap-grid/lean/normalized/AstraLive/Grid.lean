import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace GridProof
open Finset

variable {n k l M : ℕ}

private theorem descent {ι : Type} [Fintype ι] (hsize : Fintype.card ι < n)
    (L : (Fin n → ℤ) →ₗ[ℤ] (ι → ℤ)) (Q T : ℤ) (hQ : 0 < Q) (hT : 0 < T)
    (divides : ∀ x, L x = 0 → ∀ i, Q ∣ T * x i) : Q ≤ T := by
  classical
  have notinj : ¬Function.Injective L := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hle
    exact hsize.not_ge hle
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp notinj
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  let P (m : ℕ) := ∃ z : Fin n → ℤ, L z = 0 ∧ z i ≠ 0 ∧ (z i).natAbs = m
  have hp : ∃ m, P m :=
    ⟨_, x-y, by rw [map_sub, he, sub_self], sub_ne_zero.mpr hi, rfl⟩
  obtain ⟨z, hz, hi', hm⟩ := Nat.find_spec hp
  choose w hw using divides z hz
  have hvec : T • z = Q • w := funext hw
  have hw0 : L w = 0 := by
    have h := congrArg L hvec
    rw [map_smul, map_smul, hz, smul_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hQ.ne'
  have hn : w i ≠ 0 := by
    intro hn
    exact (mul_ne_zero hT.ne' hi') ((hw i).trans (by rw [hn, mul_zero]))
  have hmin := Nat.find_min' hp (m := (w i).natAbs) ⟨w, hw0, hn, rfl⟩
  rw [← hm] at hmin
  have habs := congrArg Int.natAbs (hw i)
  rw [Int.natAbs_mul, Int.natAbs_mul] at habs
  have hh : Q.natAbs ≤ T.natAbs :=
    Nat.le_of_mul_le_mul_right (habs.symm.le.trans (Nat.mul_le_mul_left _ hmin))
      (Int.natAbs_pos.mpr hn)
  omega

private def shift (n : ℕ) : Module.End ℤ (Fin n → ℤ) where
  toFun y i := ∑ j, (if i.val = j.val + 1 then y j else 0)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero]

private def form (v : Fin n → ℤ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun y := ∑ j, v j * y j
  map_add' _ _ := by simp [mul_add, sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

private lemma basis_inj (a : Fin n → ℤ) (u v : Fin n → Fin n → ℤ)
    (D : ℤ) (hd : D ≠ 0)
    (ha : ∀ i j, (∑ t, a t * u t i * v t j) = if i = j then D else 0) :
    Function.Injective (fun c : Fin n → ℤ => fun i => ∑ t, u t i * c t) := by
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i t => u t i
  let V : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun t j => a t * v t j
  have hm : U * V = D • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ← ha]
    refine sum_congr rfl fun t _ => ?_
    change u t i * (a t * v t j) = _
    ring
  have h : U.det * V.det ≠ 0 := by
    rw [← Matrix.det_mul, hm, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hd
  exact Matrix.mulVec_injective_of_det_ne_zero (left_ne_zero_of_mul h)

private lemma act (a : Fin k → ℤ) (u v : Fin k → Fin n → ℤ)
    (x : Fin n → ℤ) (i : Fin n) :
    (∑ t, u t i * (a t * form (v t) x)) =
      ∑ j, (∑ t, a t * u t i * v t j) * x j := by
  change (∑ t, u t i * (a t * ∑ j, v t j * x j)) = _
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro t _
  ring

private lemma scalar_div (q z a b : ℤ) (hQ : q ≠ 0) (hz : |z| ≤ (M : ℤ))
    (slope : q * b = z * a) (f : ℕ → ℤ) (zero : b = 0 → f 0 = 0)
    (recurrence : ∀ j < l, b * f j = a * f (j+1)) :
    q^(l+1) ∣ (M.factorial : ℤ)^(l+1) * (a * f 0) := by
  by_cases hz0 : z = 0
  · have hb := (mul_eq_zero.mp (slope.trans (by rw [hz0,zero_mul]))).resolve_left hQ
    rw [zero hb, mul_zero, mul_zero]
    exact dvd_zero _
  have hf : z ∣ (M.factorial : ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    have hz' := abs_le.mp hz
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hz0) (by omega)
  have chain (j : ℕ) (hj : j ≤ l) : z^j * (a * f 0) = q^j * (a * f j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, mul_right_comm, ih (by omega), ← recurrence j (by omega)]
      calc
        _ = q^j * ((z*a) * f j) := by ring
        _ = _ := by rw [← slope]; ring
  have final : z^(l+1) * (a * f 0) = q^(l+1) * (b * f l) := by
    rw [pow_succ, pow_succ, mul_right_comm, chain l le_rfl]
    calc
      _ = q^l * ((z*a) * f l) := by ring
      _ = _ := by rw [← slope]; ring
  obtain ⟨r, hr⟩ := hf
  refine ⟨r^(l+1) * (b * f l), ?_⟩
  rw [hr, mul_pow, mul_right_comm, final]
  ring

private def system (l : ℕ) (b : Fin (n+k) → ℤ)
    (v : Fin (n+k) → Fin n → ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] ((Fin k × Fin l ⊕ Unit) → ℤ) :=
  LinearMap.pi (fun idx =>
    match idx with
    | .inl (t,j) => (form (v (Fin.natAdd n t))).comp ((shift n) ^ j.val)
    | .inr _ => ∑ t : Fin n, if b (Fin.castAdd k t) = 0 then form (v (Fin.castAdd k t)) else 0)

private theorem omit_last (b : Fin (n+k) → ℤ) (v : Fin (n+k) → Fin n → ℤ)
    (x : Fin n → ℤ) (hx : system l b v x = 0)
    (uniq : ∀ i j : Fin (n+k), i.val < n → j.val < n → b i = 0 → b j = 0 → i = j)
    (t : Fin n) (ht : b (Fin.castAdd k t) = 0) :
    form (v (Fin.castAdd k t)) x = 0 := by
  have h := congrFun hx (.inr ())
  change (∑ i : Fin n,
    if b (Fin.castAdd k i) = 0 then form (v (Fin.castAdd k i)) else 0) x = 0 at h
  rw [sum_eq_single_of_mem t (mem_univ _), ite_eq_left ht] at h
  · exact h
  intro i _ hi
  apply ite_eq_right
  intro hb
  exact hi (Fin.castAdd_injective n k (uniq _ _ i.isLt t.isLt hb ht))

private theorem step_power (D : ℤ) (hD : 0 < D)
    (a b : Fin (n+k) → ℤ) (u v : Fin (n+k) → Fin n → ℤ)
    (first : ∀ i j, (∑ t : Fin n, a (Fin.castAdd k t) * u (Fin.castAdd k t) i *
        v (Fin.castAdd k t) j) = if i = j then D else 0)
    (second : ∀ i j, (∑ t, b t * u t i * v t j) = if i.val = j.val + 1 then D else 0)
    (x : Fin n → ℤ) (hx : system l b v x = 0) (j : ℕ) (hj : j < l) (t : Fin n) :
    b (Fin.castAdd k t) * form (v (Fin.castAdd k t)) (((shift n)^j) x) =
      a (Fin.castAdd k t) * form (v (Fin.castAdd k t)) (((shift n)^(j+1)) x) := by
  let y := ((shift n)^j) x
  let A := fun i : Fin n => a (Fin.castAdd k i)
  let U := fun i : Fin n => u (Fin.castAdd k i)
  let V := fun i : Fin n => v (Fin.castAdd k i)
  have hi := basis_inj A U V D hD.ne' first
  apply congrFun (hi (a₁ := fun r => b (Fin.castAdd k r) * form (V r) y)
    (a₂ := fun r => A r * form (V r) (((shift n)^(j+1)) x)) ?_) t
  funext i
  have hleft := act b u v y i
  rw [Fin.sum_univ_add] at hleft
  have hz : (∑ r : Fin k, u (Fin.natAdd n r) i *
      (b (Fin.natAdd n r) * form (v (Fin.natAdd n r)) y)) = 0 := by
    refine sum_eq_zero fun r _ => ?_
    have hzero : form (v (Fin.natAdd n r)) y = 0 := congrFun hx (.inl (r, ⟨j,hj⟩))
    rw [hzero, mul_zero, mul_zero]
  rw [hz, add_zero] at hleft
  refine hleft.trans ?_
  dsimp only
  rw [act A U V]
  have hnext : ((shift n)^(j+1)) x = shift n y := by rw [pow_succ']; rfl
  change ∀ i j, (∑ t, A t * U t i * V t j) = if i = j then D else 0 at first
  simp only [second, first, hnext, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  change _ = D * ∑ j : Fin n, if i.val = j.val + 1 then y j else 0
  simp only [Finset.mul_sum, mul_ite, mul_zero]

theorem normalized (n k M : ℕ) (hn : 2 ≤ n) (hk : 0 < k) :
    ∃ H : ℕ, ∀ (q : ℕ) (D : ℤ), 0 < q → 0 < D →
    ∀ (a b : Fin (n+k) → ℤ) (u v : Fin (n+k) → Fin n → ℤ),
    (∀ i j : Fin n, (∑ t, a t * u t i * v t j) = if i = j then D else 0) →
    (∀ i j : Fin n, (∑ t, b t * u t i * v t j) =
      if i.val = j.val + 1 then D else 0) →
    (∀ t : Fin (n+k), n ≤ t.val → a t = 0) →
    (∀ t : Fin (n+k), t.val < n →
       ∃ z : ℤ, |z| ≤ (M : ℤ) ∧ (q : ℤ) * b t = z * a t) →
    (∀ i j : Fin (n+k), i.val < n → j.val < n → b i = 0 → b j = 0 → i = j) →
    (q : ℤ)^((n+k-2)/k) ≤ (H : ℤ) * D := by
  let l := (n-2)/k
  have hd : (n+k-2)/k = l+1 := by
    rw [show n+k-2 = n-2 + k*1 by omega, Nat.add_mul_div_left _ _ hk]
  have hsize : Fintype.card (Fin k × Fin l ⊕ Unit) < n := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have := Nat.mul_div_le (n-2) k
    unfold l
    omega
  refine ⟨M.factorial^(l+1), ?_⟩
  intro q D hq hD a b u v first second vanish slope uniq
  let A := fun t : Fin n => a (Fin.castAdd k t)
  let U := fun t : Fin n => u (Fin.castAdd k t)
  let V := fun t : Fin n => v (Fin.castAdd k t)
  have hfirst (i j) : (∑ t, A t * U t i * V t j) = if i = j then D else 0 := by
    have h := first i j
    rw [Fin.sum_univ_add] at h
    have hz : (∑ t : Fin k, a (Fin.natAdd n t) * u (Fin.natAdd n t) i *
        v (Fin.natAdd n t) j) = 0 := by
      refine sum_eq_zero fun t _ => ?_
      rw [vanish _ (by simp), zero_mul, zero_mul]
    rw [hz, add_zero] at h
    exact h
  have hf : 0 < (M.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos M
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  rw [hd, Nat.cast_pow]
  apply descent hsize (system l b v) _ _ (pow_pos hq' _) (mul_pos (pow_pos hf _) hD)
  intro x hx i
  have hmain : (∑ t, U t i * (A t * form (V t) x)) = D * x i := by
    rw [act]
    simp [hfirst, ite_mul]
  rw [mul_assoc, ← hmain, Finset.mul_sum]
  apply Finset.dvd_sum
  intro t _
  obtain ⟨z, hz, h⟩ := slope (Fin.castAdd k t) t.isLt
  let f (j : ℕ) := form (V t) (((shift n)^j) x)
  have hzero (hb : b (Fin.castAdd k t) = 0) : f 0 = 0 := by
    dsimp only [f]
    rw [pow_zero]
    exact omit_last b v x hx uniq t hb
  have hrec (j : ℕ) (hj : j < l) : b (Fin.castAdd k t) * f j = A t * f (j+1) :=
    step_power D hD a b u v hfirst second x hx j hj t
  have hdiv := scalar_div q z (A t) (b (Fin.castAdd k t)) hq'.ne' hz h f hzero hrec
  rw [show f 0 = form (V t) x by dsimp only [f]; rw [pow_zero]; rfl] at hdiv
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right hdiv _

end GridProof
end
