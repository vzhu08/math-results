import AstraLive.Peeling
import AstraLive.Tight
import AstraLive.Cycle
import AstraLive.Stats

open Finset
noncomputable section
namespace GraphPolynomial.Peel

variable {n : ℕ} {A B : Mat n} {R : Finset (Fin n)}

private lemma odd_cycle (ha : Simple A) (hi : ¬ Isolate A univ) (hs : ¬ Split A)
    (hm : (edges A).card = n) (hr : Odd R.card) (hdeg : ∀ x ∈ R, 2 ≤ (nbr A R x).card) :
    val A R = -2 ∧ ∀ e ∈ within A R, val (del A e) R = 0 := by
  have hne : R.Nonempty := card_pos.mp (by have := Nat.odd_iff.mp hr; omega)
  have hd := (min_two ha hi hs hm.le hne hdeg).2
  obtain ⟨hk,hc⟩ := tight_cycle ha hi hs hm.le hne hdeg
  exact (cycle_values ha hk hd hc).2 hr

private lemma odd_pure (ha : Simple A) (hn : Odd n) (hm : (edges A).card = n)
    (hs : ¬ Split A) (ht : (∑ e ∈ edges A, score A e) = 4 * n) : val A univ = -2 := by
  have hdeg (x : Fin n) : (nbr A univ x).card = 2 :=
    (deg_eq ha x).symm.trans ((total_eq ha hm).mp ht x)
  have hi : ¬ Isolate A univ := by
    rintro ⟨x, -, hx⟩
    have h := hdeg x
    rw [hx, card_empty] at h
    contradiction
  exact (odd_cycle ha hi hs hm (by simpa) (fun x _ => (hdeg x).ge)).1

private lemma del_iso (ha : Simple A) (hi : Isolate A R) (e : Pair n) :
    val (del A e) R = 0 := by
  apply val_isolate (CycleAux.del_simple ha e)
  obtain ⟨x,hx,hiso⟩ := hi
  refine ⟨x, hx, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro y hy
  obtain ⟨hy,hadj⟩ := mem_filter.mp hy
  simp only [del, Matrix.of_apply] at hadj
  split at hadj
  · contradiction
  · exact eq_empty_iff_forall_notMem.mp hiso y (mem_filter.mpr ⟨hy,hadj⟩)

/-- Outside the pure cycle case, the nonzero constant terms appearing on edge
deletion cards are precisely the nonzero constant term of the original graph, if any. -/
private lemma odd_card (ha : Simple A) (hn : Odd n) (hm : (edges A).card = n)
    (hs : ¬ Split A) (ht : (∑ e ∈ edges A, score A e) ≠ 4 * n) {z : ℤ} (hz : z ≠ 0) :
    val A univ = z ↔ ∃ e ∈ edges A, val (del A e) univ = z := by
  by_cases hi : Isolate A univ
  · simp [val_isolate ha hi, del_iso ha hi, Ne.symm hz]
  obtain ⟨R,F,-,-,hstop,hcard,hhit,hv,hcases⟩ := peel ha univ
  rw [card_univ, Fintype.card_fin] at hcard
  rw [all_edges] at hcases
  have ho : Odd R.card := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hn; omega)
  have hne : R.Nonempty := card_pos.mp (by have := Nat.odd_iff.mp ho; omega)
  rcases hstop with hzero|hiso|hdeg
  · exact (hne.ne_empty hzero).elim
  · rw [hv, val_isolate ha hiso, mul_zero]
    refine iff_of_false (Ne.symm hz) ?_
    rintro ⟨e,he,hz'⟩
    rw [(hcases e he).1, del_iso ha hiso e, mul_zero, ite_self] at hz'
    exact hz hz'.symm
  constructor
  · intro heq
    have hproper : R ≠ univ := by
      intro h
      apply ht
      apply (total_eq ha hm).mpr
      have hd := (min_two ha hi hs hm.le hne hdeg).2
      rw [h] at hd
      exact fun x => (deg_eq ha x).trans (hd x (mem_univ _))
    obtain ⟨x,hx,y,hy,hxy⟩ := cross ha hi hs hne hproper
    obtain ⟨e,he,hends⟩ := edge_of_adj ha hxy
    have hnot : e ∉ F := by
      intro hf
      have hmem : e ∈ hit F x := mem_filter.mpr ⟨hf, by rw [hends]; simp⟩
      have hc := hhit x (mem_univ x)
      rw [ite_eq_left hx, card_eq_zero] at hc
      exact eq_empty_iff_forall_notMem.mp hc e hmem
    have hout : ¬ ends e ⊆ R := fun h => hy (h (by rw [hends]; simp))
    refine ⟨e,he,?_⟩
    rw [(hcases e he).1, ite_eq_right hnot, val_del_out hout, ← hv, heq]
  · rintro ⟨e,he,hz'⟩
    rw [(hcases e he).1] at hz'
    split at hz'
    · exact (hz hz'.symm).elim
    · by_cases hsub : ends e ⊆ R
      · have hzero := (odd_cycle ha hi hs hm ho hdeg).2 e (within_iff.mpr ⟨he,hsub⟩)
        rw [hzero, mul_zero] at hz'
        exact (hz hz'.symm).elim
      · rw [val_del_out hsub, ← hv] at hz'
        exact hz'

private lemma odd_transfer (ha : Simple A) (hb : Simple B) (hn : Odd n)
    (hm : (edges A).card = n) (hm' : (edges B).card = n) (hs : ¬ Split A)
    (hs' : ¬ Split B) (hd : agree A B)
    (ht : (∑ e ∈ edges A, score A e) ≠ 4 * n)
    (ht' : (∑ e ∈ edges B, score B e) ≠ 4 * n)
    (hz : val A univ ≠ 0) : val B univ = val A univ := by
  obtain ⟨e,he,hv⟩ := (odd_card ha hn hm hs ht hz).mp rfl
  obtain ⟨f,hf,hf'⟩ := transfer hd he
  exact (odd_card hb hn hm' hs' ht' hz).mpr ⟨f,hf,hf'.symm.trans hv⟩

theorem odd_constant {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B) (hn : Odd n)
    (hm : (edges A).card = n) (hm' : (edges B).card = n) (hs : ¬ Split A)
    (hs' : ¬ Split B) (hd : agree A B) : val A Finset.univ = val B Finset.univ := by
  have hsum := (stats ha hb hd).2.2
  by_cases ht : (∑ e ∈ edges A, score A e) = 4 * n
  · exact (odd_pure ha hn hm hs ht).trans (odd_pure hb hn hm' hs' (hsum.symm.trans ht)).symm
  have ht' : (∑ e ∈ edges B, score B e) ≠ 4 * n := fun h => ht (hsum.trans h)
  by_cases hA : val A univ = 0
  · by_cases hB : val B univ = 0
    · exact hA.trans hB.symm
    · exact odd_transfer hb ha hn hm' hm hs' hs ⟨hd.1.symm,hd.2.symm⟩ ht' ht hB
  · exact (odd_transfer ha hb hn hm hm' hs hs' hd ht ht' hA).symm

end GraphPolynomial.Peel
