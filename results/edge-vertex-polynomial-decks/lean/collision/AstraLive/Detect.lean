import AstraLive.SparseBase

open Matrix Polynomial
noncomputable section
namespace GraphPolynomial
namespace Detect

variable {n : ℕ} {A B : Mat n} {e : Pair n}

private def adj (D : Mat n) := matPolyEquiv D.charmatrix.adjugate

private lemma adj_step (D : Mat n) (k : ℕ) :
    (adj D).coeff k = (D.charpoly.coeff (k+1)) • (1 : Mat n) +
      D * (adj D).coeff (k+1) := by
  have h := congrArg matPolyEquiv (Matrix.mul_adjugate D.charmatrix)
  rw [map_mul, matPolyEquiv_charmatrix, matPolyEquiv_smul_one, sub_mul] at h
  have h' := congrArg (fun p : (Mat n)[X] => p.coeff (k+1)) h
  simp only [coeff_sub, coeff_X_mul, coeff_C_mul, coeff_map, Algebra.algebraMap_eq_smul_one] at h'
  exact sub_eq_iff_eq_add.mp h'

private lemma adj_zero (D : Mat n) : (adj D).coeff n = 0 := by
  by_cases h : adj D = 0
  · simp [h]
  apply coeff_eq_zero_of_natDegree_lt
  by_contra! hn
  have hc := adj_step D (adj D).natDegree
  have hd : D.charpoly.natDegree < (adj D).natDegree + 1 := by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
    omega
  rw [coeff_eq_zero_of_natDegree_lt hd, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    zero_smul, mul_zero, add_zero, coeff_natDegree] at hc
  exact leadingCoeff_ne_zero.mpr h hc

/-- While all shorter walk counts vanish, the indicated coefficient of the adjugate
equals the current walk count. The factor D^t permits induction on the remaining length. -/
private lemma adj_walk (D : Mat n) (u v : Fin n) (k t r : ℕ)
    (hr : r + k + 1 = n) (hz : ∀ j < k, (D ^ (t+j)) u v = 0) :
    (D ^ t * (adj D).coeff r) u v = (D ^ (t+k)) u v := by
  induction k generalizing t r with
  | zero =>
    have hp := D.charpoly_monic.coeff_natDegree
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at hp
    rw [adj_step, show r+1 = n by omega, hp, adj_zero, mul_zero, add_zero,
      one_smul, mul_one, add_zero]
  | succ k ih =>
    rw [adj_step, Matrix.mul_add, Matrix.mul_smul, mul_one, Matrix.add_apply,
      Matrix.smul_apply, show (D ^ t) u v = 0 from hz 0 (Nat.succ_pos k),
      smul_zero, zero_add, ← Matrix.mul_assoc, ← pow_succ,
      show t+k.succ = t+1+k by omega]
    refine ih (t+1) (r+1) (by omega) ?_
    intro j hj
    rw [show t+1+j = t+(j+1) by omega]
    exact hz (j+1) (by omega)

private lemma adj_first (D : Mat n) (u v : Fin n) (k r : ℕ)
    (hr : r + k + 1 = n) (hz : ∀ j < k, (D ^ j) u v = 0) :
    (D.charmatrix.adjugate u v).coeff r = (D ^ k) u v := by
  have h := adj_walk D u v k 0 r hr (by simpa using hz)
  simpa only [pow_zero, one_mul, adj, matPolyEquiv_coeff_apply, zero_add] using h

private lemma row_sub (D : Matrix (Fin n) (Fin n) ℤ[X]) (i : Fin n)
    (u v : Fin n → ℤ[X]) :
    (D.updateRow i (u-v)).det = (D.updateRow i u).det - (D.updateRow i v).det := by
  rw [sub_eq_add_neg, ← neg_one_smul ℤ[X] v, det_updateRow_add, det_updateRow_smul]
  ring

private lemma decrement (D : Matrix (Fin n) (Fin n) ℤ[X]) {u v : Fin n} (huv : u ≠ v) :
    ((D.updateRow u (D u - Pi.single v 1)).updateRow v (D v - Pi.single u 1)).det =
      D.det - D.adjugate v u - D.adjugate u v -
        ((D.updateRow u (Pi.single u 1)).updateRow v (Pi.single v 1)).det := by
  rw [row_sub, updateRow_comm D huv, updateRow_eq_self,
    row_sub, updateRow_eq_self, updateRow_comm D huv, row_sub,
    updateRow_comm D huv.symm, updateRow_eq_self,
    updateRow_comm D huv.symm, Edge.mixed D huv, adjugate_apply, adjugate_apply]
  ring

private def entry (A : Mat n) (e : Pair n) :=
  (del A e).charmatrix.adjugate e.1 e.2

private lemma reverse_card (ha : Simple A) (he : e ∈ edges A) :
    X ^ 2 * (del A e).charpoly - (pin A e).charpoly =
    X ^ 2 * (A.charpoly + (entry A e + entry A e)) := by
  obtain ⟨h, huv'⟩ := Peel.edge_iff.mp he
  have huv := h.ne
  have hvu' : A e.2 e.1 = 1 := (ha.2.1 e.2 e.1).trans huv'
  let D := (del A e).charmatrix
  have hdel : A.charmatrix =
      (D.updateRow e.1 (D e.1 - Pi.single e.2 1)).updateRow e.2
        (D e.2 - Pi.single e.1 1) := by
    ext i j
    by_cases hi : i = e.1
    · subst i
      by_cases hj : j = e.2
      · subst j
        simp [D, del, updateRow_apply, huv, huv']
      · simp [D, del, updateRow_apply, huv, hj, charmatrix_apply]
    by_cases hi' : i = e.2
    · subst i
      by_cases hj : j = e.1
      · subst j
        simp [D, del, updateRow_apply, hvu', charmatrix_apply]
      · simp [D, del, updateRow_apply, hi, hj, charmatrix_apply]
    simp [D, del, updateRow_apply, hi, hi', charmatrix_apply]
  have hpin : (pin A e).charmatrix.det = X ^ 2 *
      ((D.updateRow e.1 (Pi.single e.1 1)).updateRow e.2 (Pi.single e.2 1)).det := by
    apply Edge.padded _ _ huv X
    · funext j
      simp [pin, charmatrix_apply, diagonal_apply, Pi.single_apply, eq_comm]
    · funext j
      simp [pin, charmatrix_apply, diagonal_apply, Pi.single_apply, eq_comm]
    · intro i j hi hi' hj hj'
      simp [D, del, pin, charmatrix_apply, hi, hi', hj, hj']
  have hs : D.IsSymm := by
    have hs' : (del A e)ᵀ = del A e :=
      Matrix.ext fun i j => (CycleAux.del_simple ha e).2.1 j i
    exact (charmatrix_transpose _).symm.trans (congrArg charmatrix hs')
  change X ^ 2 * D.det - (pin A e).charmatrix.det =
    X ^ 2 * (A.charmatrix.det + (D.adjugate e.1 e.2 + D.adjugate e.1 e.2))
  rw [hdel, decrement D huv, hpin, hs.adjugate.apply e.1 e.2]
  ring

private def total (A : Mat n) := ∑ e ∈ edges A, entry A e

private lemma reverse_deck (ha : Simple A) :
    X ^ 2 * (deck A del).sum - (deck A pin).sum =
    X ^ 2 * (((edges A).card : ℤ[X]) * A.charpoly + (total A + total A)) := by
  have hsum (f : Mat n → Pair n → Mat n) :
      (deck A f).sum = ∑ e ∈ edges A, (f A e).charpoly := rfl
  have hcard (e : Pair n) (he : e ∈ edges A) := reverse_card ha he
  rw [hsum del, hsum pin, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl hcard, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib]
  rfl

private lemma total_eq_iff (ha : Simple A) (hb : Simple B) (hc : collide A B)
    (hm : 0 < (edges A).card) (hs : (edges A).card < n) (r : ℕ) :
    (total A).coeff r = (total B).coeff r ↔ r + (edges A).card ≠ n := by
  have hdel := hc.1.1
  have hpin := hc.1.2
  have hcard : (edges A).card = (edges B).card := by
    simpa only [deck, Multiset.card_map, Finset.card_val] using congrArg Multiset.card hdel
  have he := (reverse_deck ha).symm
  rw [hdel, hpin, reverse_deck hb, ← hcard] at he
  have he' := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) he
  have hr := congrArg (fun p : ℤ[X] => p.coeff r) he'
  simp only [coeff_add, coeff_natCast_mul] at hr
  have hcoef := ((edgeDeckCoefficients n (hm.trans hs)).2 A B ha hb hdel hpin).1
  constructor
  · intro ht heq
    apply hc.2
    ext i
    by_cases hi : i + (edges A).card = n
    · have hi' : i = r := by omega
      subst i
      rw [ht] at hr
      have hp : ((edges A).card : ℤ) ≠ 0 := by omega
      exact mul_left_cancel₀ hp (add_right_cancel hr)
    · exact hcoef i hi
  · intro hne
    have hr' : A.charpoly.coeff r = B.charpoly.coeff r := hcoef r hne
    rw [hr'] at hr
    omega

private lemma pow_nonneg (ha : Simple A) (k : ℕ) (i j : Fin n) : 0 ≤ (A^k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro z _
    exact mul_nonneg (ih i z) (by rcases ha.2.2 z j with h|h <;> simp [h])

private lemma walk_zero (ha : Simple A) (k : ℕ) (ht : ¬ alternate A k)
    (e : Pair n) (he : e ∈ edges A) : (del A e ^ k) e.1 e.2 = 0 := by
  exact le_antisymm (le_of_not_gt (fun h => ht ⟨e,he,h⟩))
    (pow_nonneg (CycleAux.del_simple ha e) k _ _)

private lemma total_zero (ha : Simple A) (k r : ℕ) (hr : r + k + 1 = n)
    (ht : ∀ j < k, ¬ alternate A j) :
    (total A).coeff r = 0 ↔ ¬ alternate A k := by
  have hc (e : Pair n) (he : e ∈ edges A) :
      (entry A e).coeff r = (del A e ^ k) e.1 e.2 :=
    adj_first (del A e) e.1 e.2 k r hr (fun j hj => walk_zero ha j (ht j hj) e he)
  have hp (e : Pair n) (_ : e ∈ edges A) : 0 ≤ (del A e ^ k) e.1 e.2 :=
    pow_nonneg (CycleAux.del_simple ha e) k _ _
  rw [total, finsetSum_coeff, Finset.sum_congr rfl hc, Finset.sum_eq_zero_iff_of_nonneg hp]
  refine ⟨fun hz h => ?_, walk_zero ha k⟩
  obtain ⟨e,he,hpos⟩ := h
  exact hpos.ne' (hz e he)

end Detect

theorem detect {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B)
    (hc : collide A B) (hm : 0 < (edges A).card) (hs : (edges A).card < n)
    (ht : ∀ k, ¬ alternate A k) :
    (∀ k, k+1 < (edges A).card → ¬ alternate B k) ∧ alternate B ((edges A).card - 1) := by
  have first (k : ℕ) (hk : k < n) (hl : ∀ j < k, ¬ alternate B j) :
      ¬ alternate B k ↔ k+1 ≠ (edges A).card := by
    let r := n - (k+1)
    have hr : r+k+1 = n := by unfold r; omega
    have hzero := (Detect.total_zero ha k r hr (fun j _ => ht j)).mpr (ht k)
    have he := Detect.total_eq_iff ha hb hc hm hs r
    rw [hzero, eq_comm, Detect.total_zero hb k r hr hl] at he
    exact he.trans (by omega)
  have earlier (k : ℕ) (hk : k+1 < (edges A).card) : ¬ alternate B k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      exact (first k (by omega) (fun j hj => ih j hj (by omega))).mpr hk.ne
  refine ⟨earlier, ?_⟩
  by_contra h
  exact (first _ (by omega) (fun j hj => earlier j (by omega))).mp h (by omega)

end GraphPolynomial
