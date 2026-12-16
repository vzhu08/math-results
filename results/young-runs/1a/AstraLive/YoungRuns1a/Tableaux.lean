import AstraLive.YoungRuns1a.Definitions
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace YoungRuns1a

@[simp] theorem mem_rowSet {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (i : Fin m) :
    i ∈ rowSet w r ↔ w i = r := by simp [rowSet]

@[simp] theorem mem_prefixSet {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (k : ℕ)
    (i : Fin m) : i ∈ prefixSet w r k ↔ w i = r ∧ i.val < k := by simp [prefixSet]

private theorem label_iff_prefixCount {m n : ℕ} {w : Fin m → Fin 3} {r : Fin 3}
    (e : Fin n ≃o ↥(rowSet w r)) (c : Fin n) (k : ℕ) :
    (e c).val.val < k ↔ c.val < prefixCount w r k := by
  constructor
  · intro hc
    have hcard := Finset.card_le_card_of_injOn (s := Finset.Iic c)
      (t := prefixSet w r k) (fun j => (e j).val) (by
        intro j hj
        have hjc : j ≤ c := Finset.mem_Iic.mp hj
        exact (mem_prefixSet ..).mpr ⟨(mem_rowSet ..).mp (e j).property,
          lt_of_le_of_lt (e.monotone hjc) hc⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h))
    exact Nat.lt_of_succ_le
      (show c.val + 1 ≤ (prefixSet w r k).card by simpa only [Fin.card_Iic] using hcard)
  · intro hc
    by_contra! h
    let f (i : Fin m) := if hi : i ∈ rowSet w r then e.symm ⟨i, hi⟩ else c
    have hcard := Finset.card_le_card_of_injOn (s := prefixSet w r k)
      (t := Finset.Iio c) f (by
        intro i hi
        obtain ⟨hiw, hik⟩ := (mem_prefixSet ..).mp hi
        have hir := (mem_rowSet ..).mpr hiw
        have hlt : (⟨i, hir⟩ : ↥(rowSet w r)) < e c := by
          change i.val < (e c).val.val
          exact lt_of_lt_of_le hik h
        change f i ∈ Finset.Iio c
        exact Finset.mem_Iio.mpr (by
          simpa only [f, dite_eq_left hir, OrderIso.symm_apply_apply] using
            e.symm.strictMono hlt))
      (by
        intro i hi j hj hij
        have hir := (mem_rowSet ..).mpr ((mem_prefixSet ..).mp hi).1
        have hjr := (mem_rowSet ..).mpr ((mem_prefixSet ..).mp hj).1
        have he : e.symm ⟨i, hir⟩ = e.symm ⟨j, hjr⟩ := by
          simpa only [f, dite_eq_left hir, dite_eq_left hjr] using hij
        exact congrArg Subtype.val (e.symm.injective he))
    simp only [Fin.card_Iio] at hcard
    exact (Nat.not_lt_of_ge hcard) hc

private def Tableau.rowOrder {n : ℕ} (T : Tableau n) (r : Fin 3) :
    Fin n ≃o ↥(rowSet T.word r) where
  toFun c := ⟨T.entry (r, c), by simp [Tableau.word]⟩
  invFun i := (T.entry.symm i.val).2
  left_inv c := by simp
  right_inv i := by
    have hr := (mem_rowSet ..).mp i.property
    apply Subtype.ext
    change T.entry (r, (T.entry.symm i.val).2) = i.val
    have h : (r, (T.entry.symm i.val).2) = T.entry.symm i.val := Prod.ext hr.symm rfl
    exact (congrArg T.entry h).trans (T.entry.apply_symm_apply i.val)
  map_rel_iff' := by
    intro a b
    exact (T.rows r).le_iff_le

def Tableau.toBallotWord {n : ℕ} (T : Tableau n) : BallotWord n where
  word := T.word
  balanced r := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using
      (Fintype.card_congr (T.rowOrder r).toEquiv).symm
  ballot k r s hrs := by
    by_contra! h
    have hsn : prefixCount T.word s k ≤ n := calc
      _ ≤ (rowSet T.word s).card := Finset.card_filter_le _ _
      _ = n := by
        simpa only [Fintype.card_coe, Fintype.card_fin] using
          (Fintype.card_congr (T.rowOrder s).toEquiv).symm
    let c : Fin n := ⟨prefixCount T.word r k, lt_of_lt_of_le h hsn⟩
    have hs := (label_iff_prefixCount (T.rowOrder s) c k).mpr h
    have hr := (label_iff_prefixCount (T.rowOrder r) c k).mp
      (lt_trans (T.columns hrs c) hs)
    exact Nat.lt_irrefl _ hr

private def BallotWord.rowOrder {n : ℕ} (W : BallotWord n) (r : Fin 3) :
    Fin n ≃o ↥(rowSet W.word r) :=
  (rowSet W.word r).orderIsoOfFin (W.balanced r)

def BallotWord.toTableau {n : ℕ} (W : BallotWord n) : Tableau n where
  entry :=
    { toFun := fun (r, c) => (W.rowOrder r c).val
      invFun := fun i => (W.word i, (W.rowOrder (W.word i)).symm ⟨i, by simp⟩)
      left_inv := by
        rintro ⟨r, c⟩
        have h := (mem_rowSet ..).mp (W.rowOrder r c).property
        dsimp
        generalize hi : (W.rowOrder r c).val = i at h ⊢
        subst r
        congr 1
        apply (W.rowOrder (W.word i)).injective
        rw [OrderIso.apply_symm_apply]
        exact Subtype.ext hi.symm
      right_inv := by intro i; simp }
  rows r := fun _ _ h => (W.rowOrder r).strictMono h
  columns := by
    intro r s hrs c
    let k := (W.rowOrder s c).val.val + 1
    have hs : c.val < prefixCount W.word s k :=
      (label_iff_prefixCount (W.rowOrder s) c k).mp (Nat.lt_succ_self _)
    have hr := (label_iff_prefixCount (W.rowOrder r) c k).mpr
      (lt_of_lt_of_le hs (W.ballot k r s hrs))
    change (W.rowOrder r c).val.val < (W.rowOrder s c).val.val
    have hle : (W.rowOrder r c).val.val ≤ (W.rowOrder s c).val.val :=
      Nat.lt_succ_iff.mp hr
    refine lt_of_le_of_ne hle fun h => ?_
    have he := Fin.ext h
    have h₁ := (mem_rowSet ..).mp (W.rowOrder r c).property
    have h₂ := (mem_rowSet ..).mp (W.rowOrder s c).property
    exact hrs.ne (h₁.symm.trans ((congrArg W.word he).trans h₂))

@[simp] theorem BallotWord.toTableau_word {n : ℕ} (W : BallotWord n) :
    W.toTableau.word = W.word := rfl

def tableauBallotEquiv (n : ℕ) : Tableau n ≃ BallotWord n where
  toFun := Tableau.toBallotWord
  invFun := BallotWord.toTableau
  left_inv T := by
    apply Tableau.ext
    apply Equiv.ext
    rintro ⟨r, c⟩
    exact (congrFun (Finset.orderEmbOfFin_unique (T.toBallotWord.balanced r)
      (fun c => (T.rowOrder r c).property) (T.rows r)) c).symm
  right_inv W := by cases W; rfl

def restrictedTableauBallotEquiv (n : ℕ) : RestrictedTableau n ≃ RestrictedBallotWord n :=
  (tableauBallotEquiv n).subtypeEquiv fun _ => Iff.rfl

theorem G_eq_card_ballotWord (n : ℕ) : G n = Nat.card (RestrictedBallotWord n) :=
  Nat.card_congr (restrictedTableauBallotEquiv n)

end YoungRuns1a
