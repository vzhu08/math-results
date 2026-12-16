import AstraLive.OddRunTableaux
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

namespace YoungRuns

variable {n : ℕ}

private def rowOf (e : Cell n ≃ Label n) (k : Label n) : Row := (e.symm k).1

private theorem mem_rowFiber {w : Label n → Row} {k : Label n} {r : Row} :
    k ∈ rowFiber w r ↔ w k = r := by
  simp only [rowFiber, Finset.mem_filter, Finset.mem_univ, true_and]

private def rowEquiv (e : Cell n ≃ Label n) (r : Row) : Fin n ≃ rowFiber (rowOf e) r where
  toFun c := ⟨e (r, c), mem_rowFiber.mpr (by simp [rowOf])⟩
  invFun k := (e.symm k.val).2
  left_inv c := by simp
  right_inv k := by
    have hr : (e.symm k.val).1 = r := mem_rowFiber.mp (Finset.coe_mem k)
    apply Subtype.ext
    calc
      e (r, (e.symm k.val).2) = e ((e.symm k.val).1, (e.symm k.val).2) :=
        congrArg (fun row => e (row, (e.symm k.val).2)) hr.symm
      _ = k.val := e.apply_symm_apply k.val

private theorem balanced (e : Cell n ≃ Label n) (r : Row) :
    (rowFiber (rowOf e) r).card = n := by
  simpa using (Fintype.card_congr (rowEquiv e r)).symm

private theorem prefix_as_columns (e : Cell n ≃ Label n) (r : Row) (k : Label n) :
    prefixCount (rowOf e) r k =
      (Finset.univ.filter fun c : Fin n => e (r, c) ≤ k).card := by
  unfold prefixCount
  symm
  apply Finset.card_bij (fun c _ => e (r, c))
  · intro c hc
    exact Finset.mem_filter.mpr
      ⟨mem_rowFiber.mpr (by simp [rowOf]), (Finset.mem_filter.mp hc).2⟩
  · intro a _ b _ hab
    exact congrArg Prod.snd (e.injective hab)
  · intro x hx
    obtain ⟨hr, hk⟩ := Finset.mem_filter.mp hx
    have hrow : (e.symm x).1 = r := mem_rowFiber.mp hr
    refine ⟨(e.symm x).2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← hrow, Prod.eta, Equiv.apply_symm_apply]
    · rw [← hrow, Prod.eta, Equiv.apply_symm_apply]

private theorem entry_le_iff (e : Cell n ≃ Label n)
    (rows : ∀ r, StrictMono fun c => e (r, c)) (r : Row) (c : Fin n) (k : Label n) :
    e (r, c) ≤ k ↔ c.val < prefixCount (rowOf e) r k := by
  rw [prefix_as_columns]
  let s := Finset.univ.filter fun j : Fin n => e (r, j) ≤ k
  change e (r, c) ≤ k ↔ c.val < s.card
  constructor
  · intro hc
    have hsub : Finset.Iic c ⊆ s := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rows r).monotone
        (Finset.mem_Iic.mp hj) |>.trans hc⟩
    have h := Finset.card_le_card hsub
    simp at h
    omega
  · intro hcnt
    by_contra! hc
    have hsub : s ⊆ Finset.Iio c := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hjc
      exact (not_le.mpr hc) ((rows r).monotone hjc |>.trans (Finset.mem_filter.mp hj).2)
    have h := Finset.card_le_card hsub
    simp at h
    omega

private theorem ballot_of_columns (e : Cell n ≃ Label n)
    (columns : ∀ c, StrictMono fun r => e (r, c)) (k : Label n) :
    Antitone fun r => prefixCount (rowOf e) r k := by
  intro r s hrs
  change prefixCount (rowOf e) s k ≤ prefixCount (rowOf e) r k
  rw [prefix_as_columns, prefix_as_columns]
  exact Finset.card_le_card fun c hc => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (columns c).monotone hrs |>.trans (Finset.mem_filter.mp hc).2⟩

private theorem columns_of_ballot (e : Cell n ≃ Label n)
    (rows : ∀ r, StrictMono fun c => e (r, c))
    (ballot : ∀ k, Antitone fun r => prefixCount (rowOf e) r k) (c : Fin n) :
    StrictMono fun r => e (r, c) := by
  intro r s hrs
  have hs := (entry_le_iff e rows s c (e (s, c))).mp le_rfl
  have hr := (entry_le_iff e rows r c (e (s, c))).mpr
    (hs.trans_le (ballot _ hrs.le))
  exact lt_of_le_of_ne hr fun he => hrs.ne (congrArg Prod.fst (e.injective he))

private def toWord (T : OddTableau n) : OddBallotWord n :=
  ⟨rowOf T.val, balanced _, ballot_of_columns _ T.property.2.1, T.property.2.2⟩

private noncomputable def orderedFiber (w : OddBallotWord n) (r : Row) :
    Fin n ≃o rowFiber w.val r :=
  (rowFiber w.val r).orderIsoOfFin (w.property.1 r)

private noncomputable def wordEntries (w : OddBallotWord n) : Cell n ≃ Label n :=
  (Equiv.sigmaEquivProd Row (Fin n)).symm.trans
    ((Equiv.sigmaCongrRight fun r => (orderedFiber w r).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_coe.trans mem_rowFiber)).trans
    (Equiv.sigmaFiberEquiv w.val))

private theorem entries_rows (w : OddBallotWord n) (r : Row) :
    StrictMono fun c => wordEntries w (r, c) :=
  (orderedFiber w r).strictMono

private theorem entries_word (w : OddBallotWord n) : rowOf (wordEntries w) = w.val := rfl

private noncomputable def toTableau (w : OddBallotWord n) : OddTableau n := by
  refine ⟨wordEntries w, entries_rows w, columns_of_ballot _ (entries_rows w) ?_, ?_⟩
  · rw [entries_word]
    exact w.property.2.1
  · change OddRuns (rowOf (wordEntries w))
    rw [entries_word]
    exact w.property.2.2

private theorem entries_unique (e f : Cell n ≃ Label n)
    (he : ∀ r, StrictMono fun c => e (r, c)) (hf : ∀ r, StrictMono fun c => f (r, c))
    (w : rowOf e = rowOf f) : e = f := by
  ext ⟨r, c⟩
  apply le_antisymm
  · apply (entry_le_iff e he r c (f (r, c))).mpr
    rw [w]
    exact (entry_le_iff f hf r c (f (r, c))).mp le_rfl
  · apply (entry_le_iff f hf r c (e (r, c))).mpr
    rw [← w]
    exact (entry_le_iff e he r c (e (r, c))).mp le_rfl

noncomputable def oddTableauEquivBallotWord (n : ℕ) : OddTableau n ≃ OddBallotWord n where
  toFun := toWord
  invFun := toTableau
  left_inv T := by
    apply Subtype.ext
    exact entries_unique _ _ (entries_rows (toWord T)) T.property.1 (entries_word (toWord T))
  right_inv w := Subtype.ext (entries_word w)

theorem H_eq_card_odd_ballot_word (n : ℕ) : H n = Fintype.card (OddBallotWord n) :=
  Fintype.card_congr (oddTableauEquivBallotWord n)

end YoungRuns
