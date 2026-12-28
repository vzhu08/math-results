import AstraLive.SparseBase

open Matrix Polynomial
noncomputable section
namespace GraphPolynomial
namespace Trace

variable {n : ℕ} {A B : Mat n} {e : Pair n}

private lemma adjacent (ha : Simple A) (i j : Fin n) :
    A i j = 1 ↔ pair i j ∈ edges A := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [pair, min_eq_left h.le, max_eq_right h.le, h]
  · simp [pair, ha.1]
  · simp [pair, min_eq_right h.le, max_eq_left h.le, h, ha.2.1 i j]

private lemma pair_iff (i j a b : Fin n) :
    pair i j = pair a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp only [pair, Prod.mk.injEq, min_def, max_def]
  split_ifs <;> omega

private lemma triangle_eval (ha : Simple A) (ht : triangle A) :
    A.charpoly.eval (-1) = 0 := by
  obtain ⟨f,hf,he⟩ := ht
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have h20 : f 2 ≠ f 0 := hf.ne (by decide)
  rw [Matrix.eval_charpoly, map_neg, map_one]
  apply Matrix.det_zero_of_row_eq h01
  funext i
  have h0 := adjacent ha (f 0) i
  have h1 := adjacent ha (f 1) i
  simp only [he, Finset.mem_insert, Finset.mem_singleton, pair_iff] at h0 h1
  have hh := ha.2.2 (f 0) i
  have hk := ha.2.2 (f 1) i
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply]
  grind

private lemma claw_eval (hb : Simple B) (hc : claw B) :
    B.charpoly.eval (-1) ≠ 0 := by
  obtain ⟨f,hf,he⟩ := hc
  let L : Finset (Fin n) := {f 1, f 2, f 3}
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h03 : f 0 ≠ f 3 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have h13 : f 1 ≠ f 3 := hf.ne (by decide)
  have h23 : f 2 ≠ f 3 := hf.ne (by decide)
  have hL (i : Fin n) : B (f 0) i = 1 ↔ i ∈ L := by
    rw [adjacent hb, he]
    simp only [L, Finset.mem_insert, Finset.mem_singleton, pair_iff]
    grind
  have hzero (i j : Fin n) (hi : i ≠ f 0) (hj : j ≠ f 0) : B i j = 0 := by
    apply (hb.2.2 i j).resolve_right
    rw [adjacent hb, he]
    simp only [Finset.mem_insert, Finset.mem_singleton, pair_iff]
    grind
  rw [Matrix.eval_charpoly, map_neg, map_one]
  intro hd
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, sub_eq_zero] at h
  have heq (i : Fin n) : -v i = ∑ j, B i j * v j := congrFun h i
  have hv' (i : Fin n) (hi : i ≠ f 0) : -v i = B i (f 0) * v (f 0) := by
    rw [heq, Finset.sum_eq_single (f 0)]
    · intro j _ hj
      rw [hzero i j hi hj, zero_mul]
    · simp
  have hleaf (i : Fin n) (hi : i ∈ L) : v i = -v (f 0) := by
    have hne : i ≠ f 0 := by
      intro heq'
      rw [heq'] at hi
      simp [L, h01, h02, h03] at hi
    have hv'' := hv' i hne
    rw [hb.2.1, (hL i).mpr hi, one_mul] at hv''
    omega
  have hcenter := heq (f 0)
  have hsum : ∑ j ∈ L, B (f 0) j * v j = ∑ j, B (f 0) j * v j := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    rw [(hb.2.2 (f 0) j).resolve_right (fun h => hj ((hL j).mp h)), zero_mul]
  have hterm (j : Fin n) (hj : j ∈ L) : B (f 0) j * v j = -v (f 0) := by
    rw [(hL j).mpr hj, hleaf j hj, one_mul]
  have hcard : L.card = 3 := by simp [L, h12, h13, h23]
  rw [← hsum, Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul] at hcenter
  have hv0 : v (f 0) = 0 := by omega
  apply hv
  funext i
  by_cases hi : i = f 0
  · rw [hi]
    exact hv0
  have hi' := hv' i hi
  rw [hv0, mul_zero, neg_eq_zero] at hi'
  exact hi'

end Trace

theorem triangle_ne {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B) (ht : triangle A)
    (hc : claw B) : A.charpoly ≠ B.charpoly := by
  intro heq
  have h := Trace.triangle_eval ha ht
  rw [heq] at h
  exact Trace.claw_eval hb hc h

end GraphPolynomial
