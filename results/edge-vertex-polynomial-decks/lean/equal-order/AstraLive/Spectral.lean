import AstraLive.GraphBase
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Matrix Polynomial Set
noncomputable section
namespace GraphPolynomial

namespace Spectral
variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev RM (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def realM (A : Mat n) : RM n := A.map (algebraMap ℤ ℝ)

@[simp] lemma entry (A : Mat n) (i j : Fin n) : realM A i j = (A i j : ℝ) := rfl

lemma symm {A : Mat n} (ha : Simple A) : (realM A).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial, entry, entry, ha.2.1]

lemma nonneg {A : Mat n} (ha : Simple A) (i j : Fin n) : 0 ≤ realM A i j := by
  rw [entry]
  rcases ha.2.2 i j with h | h <;> simp [h]

lemma shift (A : RM n) (x : ℝ) (v : Vec n) :
    (scalar (Fin n) x - A) *ᵥ v = x • v - A *ᵥ v := by
  rw [sub_mulVec, scalar_apply]
  congr 1
  exact funext (mulVec_diagonal _ _)

lemma spec_iff {A : RM n} {x : ℝ} :
    x ∈ spectrum ℝ A ↔ ∃ v : Vec n, v ≠ 0 ∧ A *ᵥ v = x • v := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  simp only [shift, sub_eq_zero, eq_comm]

lemma root_spec {A : Mat n} {x : ℝ} :
    aeval x A.charpoly = 0 ↔ x ∈ spectrum ℝ (realM A) := by
  rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def, realM, charpoly_map, eval_map, aeval_def]

lemma root_vec {A : Mat n} {x : ℝ} :
    aeval x A.charpoly = 0 ↔ ∃ v : Vec n, v ≠ 0 ∧ realM A *ᵥ v = x • v :=
  root_spec.trans spec_iff

def Bound (A : Mat n) (x : ℝ) : Prop :=
  ∀ y : ℝ, aeval y A.charpoly = 0 → y ≤ x

lemma top {A : Mat n} (ha : Simple A) (i : Fin n) :
    ∃ x : ℝ, aeval x A.charpoly = 0 ∧ Bound A x := by
  have h := symm ha
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ h.eigenvalues ⟨i, Finset.mem_univ i⟩
  refine ⟨h.eigenvalues j, root_spec.mpr (h.eigenvalues_mem_spectrum_real _), ?_⟩
  intro y hy
  rw [root_spec, h.spectrum_real_eq_range_eigenvalues] at hy
  obtain ⟨k, rfl⟩ := hy
  exact hj k (Finset.mem_univ _)

-- The shift is positive semidefinite since all eigenvalues of A are at most x.
lemma psd {A : Mat n} {x : ℝ} (ha : (realM A).IsHermitian) (hx : Bound A x) :
    (scalar (Fin n) x - realM A).PosSemidef := by
  have hs : (scalar (Fin n) x - realM A).IsHermitian := by
    rw [scalar_apply]
    exact (isHermitian_diagonal _).sub ha
  apply hs.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let y := hs.eigenvalues i
  obtain ⟨v, hv, hev⟩ := spec_iff.mp (hs.eigenvalues_mem_spectrum_real i)
  rw [shift] at hev
  have h : realM A *ᵥ v = (x - y) • v := by
    rw [sub_smul]
    change x • v - _ = y • v at hev
    rw [← hev, sub_sub_cancel]
  have ht := hx (x - y) (root_vec.mpr ⟨v, hv, h⟩)
  change 0 ≤ y
  linarith

lemma form_le {A : Mat n} {x : ℝ} (ha : (realM A).IsHermitian) (hx : Bound A x)
    (v : Vec n) : v ⬝ᵥ (realM A *ᵥ v) ≤ x * (v ⬝ᵥ v) := by
  have h := (psd ha hx).dotProduct_mulVec_nonneg v
  rw [star_trivial, shift, dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

lemma form_eq {A : Mat n} {x : ℝ} (ha : (realM A).IsHermitian) (hx : Bound A x)
    {v : Vec n} (he : v ⬝ᵥ (realM A *ᵥ v) = x * (v ⬝ᵥ v)) :
    realM A *ᵥ v = x • v := by
  have h := (psd ha hx).dotProduct_mulVec_zero_iff (x := v)
  rw [star_trivial, shift, dotProduct_sub, dotProduct_smul, smul_eq_mul, he] at h
  exact (sub_eq_zero.mp (h.mp (sub_self _))).symm

lemma positive {A : Mat n} {x : ℝ} (ha : Simple A) (hx : Bound A x)
    {e : Pair n} (he : e ∈ edges A) : 0 < x := by
  let v := fun _ : Fin n => (1 : ℝ)
  have hpos : 0 < v ⬝ᵥ (realM A *ᵥ v) := by
    simp only [v, dotProduct, mulVec, mul_one, one_mul]
    have hnn (i : Fin n) : 0 ≤ ∑ j, realM A i j :=
      Finset.sum_nonneg fun j _ => nonneg ha i j
    refine Finset.sum_pos' (fun i _ => hnn i) ⟨e.1, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun j _ => nonneg ha e.1 j) ⟨e.2, Finset.mem_univ _, ?_⟩
    have he' : A e.1 e.2 = 1 := (Finset.mem_filter.mp he).2.2
    simp [he']
  have h := hpos.trans_le (form_le (symm ha) hx v)
  exact pos_of_mul_pos_left h (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma symm_del {A : Mat n} (ha : Simple A) (e : Pair n) :
    (realM (del A e)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial, entry, entry]
  have he : (j = e.1 ∧ i = e.2 ∨ j = e.2 ∧ i = e.1) ↔
      (i = e.1 ∧ j = e.2 ∨ i = e.2 ∧ j = e.1) := by tauto
  simp only [del, of_apply, he, ha.2.1 j i]

-- Taking entrywise absolute values of v compensates for the loss of an edge.
lemma del_bound {A : Mat n} {x : ℝ} (ha : Simple A) (hx : Bound A x) (e : Pair n) :
    Bound (del A e) x := by
  intro y hy
  obtain ⟨v, hv, hev⟩ := root_vec.mp hy
  let w := fun i => |v i|
  have hw : w ⬝ᵥ w = v ⬝ᵥ v := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change |v i| * |v i| = v i * v i
    rw [← sq, sq_abs, sq]
  have hm : v ⬝ᵥ (realM (del A e) *ᵥ v) ≤ w ⬝ᵥ (realM A *ᵥ w) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hij : realM (del A e) i j = 0 ∨ realM (del A e) i j = realM A i j := by
      simp only [entry, del, of_apply]
      split <;> simp
    rcases hij with h | h
    · rw [h, zero_mul, mul_zero]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (nonneg ha i j) (abs_nonneg _))
    · rw [h]
      refine (le_abs_self _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (nonneg ha i j)]
  have hxy := hm.trans (form_le (symm ha) hx w)
  rw [hev, dotProduct_smul, smul_eq_mul, hw] at hxy
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => hv (dotProduct_self_eq_zero.mp h.symm))
  exact le_of_mul_le_mul_right hxy hp

lemma same_side {A : Mat n} (ha : Simple A) {S : Finset (Fin n)}
    (cut : ∀ e ∈ edges A, ends e ⊆ S ∨ ends e ⊆ Sᶜ)
    (i j : Fin n) (hij : A i j ≠ 0) : i ∈ S ↔ j ∈ S := by
  have hone : A i j = 1 := (ha.2.2 i j).resolve_left hij
  have hne : i ≠ j := by rintro rfl; exact hij (ha.1 _)
  have he : ∃ e ∈ edges A, i ∈ ends e ∧ j ∈ ends e := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hone⟩, by simp [ends]⟩
    · exact ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (ha.2.1 j i).trans hone⟩,
        by simp [ends]⟩
  obtain ⟨e, he, hi, hj⟩ := he
  rcases cut e he with h | h
  · exact iff_of_true (h hi) (h hj)
  · exact iff_of_false (Finset.mem_compl.mp (h hi)) (Finset.mem_compl.mp (h hj))

-- Restrict the eigenvector to a side of the cut where it is nonzero.
lemma restrict_vec {A : Mat n} {S : Finset (Fin n)}
    (hc : ∀ i j, A i j ≠ 0 → (i ∈ S ↔ j ∈ S))
    {x : ℝ} {v : Vec n} (hv : realM A *ᵥ v = x • v)
    {k : Fin n} (hkv : v k ≠ 0) (hk : k ∈ S) {e : Pair n} (he : ends e ⊆ Sᶜ) :
    aeval x (pin A e).charpoly = 0 := by
  let w := fun i => if i ∈ S then v i else 0
  have hne : w ≠ 0 := Function.ne_iff.mpr ⟨k, by simpa [w, hk] using hkv⟩
  refine root_vec.mpr ⟨w, hne, ?_⟩
  have h1 := Finset.mem_compl.mp (he (show e.1 ∈ ends e by simp [ends]))
  have h2 := Finset.mem_compl.mp (he (show e.2 ∈ ends e by simp [ends]))
  have hterm (i j : Fin n) : realM (pin A e) i j * w j =
      if i ∈ S then realM A i j * v j else 0 := by
    by_cases hij : A i j = 0
    · simp [pin, hij]
    have hi := hc i j hij
    by_cases h : i ∈ S
    · have h' := hi.mp h
      have hi1 : i ≠ e.1 := fun hEq => h1 (hEq ▸ h)
      have hi2 : i ≠ e.2 := fun hEq => h2 (hEq ▸ h)
      have hj1 : j ≠ e.1 := fun hEq => h1 (hEq ▸ h')
      have hj2 : j ≠ e.2 := fun hEq => h2 (hEq ▸ h')
      simp [w, h, h', pin, hi1, hi2, hj1, hj2]
    · simp [w, h, mt hi.mpr h]
  funext i
  change (∑ j, realM (pin A e) i j * w j) = x * w i
  simp_rw [hterm]
  by_cases hi : i ∈ S
  · simpa only [w, hi, ↓reduceIte, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      using congrFun hv i
  · simp [hi, w]

lemma split_pin {A : Mat n} (ha : Simple A) (hs : Split A)
    {x : ℝ} (hx : aeval x A.charpoly = 0) :
    ∃ e ∈ edges A, aeval x (pin A e).charpoly = 0 := by
  obtain ⟨S, ⟨e, he⟩, ⟨d, hd⟩, hcut⟩ := hs
  have hc := same_side ha hcut
  obtain ⟨v, hv, hev⟩ := root_vec.mp hx
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  by_cases h : k ∈ S
  · obtain ⟨hd, hd'⟩ := Finset.mem_filter.mp hd
    exact ⟨d, hd, restrict_vec hc hev hk h hd'⟩
  · obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
    have hc' : ∀ i j, A i j ≠ 0 → (i ∈ Sᶜ ↔ j ∈ Sᶜ) :=
      fun i j hij => by simpa only [Finset.mem_compl] using not_congr (hc i j hij)
    exact ⟨e, he, restrict_vec hc' hev hk (Finset.mem_compl.mpr h) (by simpa using he')⟩

-- At a nonzero root the padded endpoint eigenvector vanishes at both
-- endpoints. Its quotient is unchanged on the corresponding edge card.
lemma from_pin {B : Mat n} (hb : Simple B) {e : Pair n} {x : ℝ}
    (hx : 0 < x) (hdel : Bound (del B e) x)
    (hp : aeval x (pin B e).charpoly = 0) : aeval x B.charpoly = 0 := by
  obtain ⟨v, hv, hev⟩ := root_vec.mp hp
  have hz (i : Fin n) (hi : i = e.1 ∨ i = e.2) : v i = 0 := by
    have hrow : (realM (pin B e) *ᵥ v) i = 0 := by
      rcases hi with rfl | rfl <;> simp [mulVec, dotProduct, pin]
    rw [hev, Pi.smul_apply, smul_eq_mul] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hx.ne'
  have h1 := hz e.1 (Or.inl rfl)
  have h2 := hz e.2 (Or.inr rfl)
  have he : realM (del B e) *ᵥ v = realM B *ᵥ v := by
    funext i
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = e.1
    · rw [hj, h1, mul_zero, mul_zero]
    by_cases hj' : j = e.2
    · rw [hj', h2, mul_zero, mul_zero]
    simp [del, hj, hj']
  have hform : v ⬝ᵥ (realM B *ᵥ v) = v ⬝ᵥ (realM (pin B e) *ᵥ v) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = e.1
    · simp [hi, h1]
    by_cases hi' : i = e.2
    · simp [hi', h2]
    congr 1
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = e.1
    · simp [hj, h1]
    by_cases hj' : j = e.2
    · simp [hj', h2]
    simp [pin, hi, hi', hj, hj']
  refine root_vec.mpr ⟨v, hv, he.symm.trans (form_eq (symm_del hb e) hdel ?_)⟩
  rw [he, hform, hev, dotProduct_smul, smul_eq_mul]

lemma match_card {A B : Mat n} {f : Mat n → Pair n → Mat n}
    (hd : deck A f = deck B f) {e : Pair n} (he : e ∈ edges A) :
    ∃ d ∈ edges B, (f B d).charpoly = (f A e).charpoly := by
  have h : (f A e).charpoly ∈ deck A f := Multiset.mem_map.mpr ⟨e, he, rfl⟩
  rw [hd] at h
  exact Multiset.mem_map.mp h

end Spectral

open Spectral in
theorem split_root {n : ℕ} {A B : Mat n} (ha : Simple A) (hb : Simple B)
    (hs : Split A) (hd : agree A B) :
    ∃ x : ℝ, 0 < x ∧ Polynomial.aeval x A.charpoly = 0 ∧ Polynomial.aeval x B.charpoly = 0 := by
  obtain ⟨e, he⟩ : (edges A).Nonempty := by
    obtain ⟨S, ⟨e, he⟩, _⟩ := hs
    exact ⟨e, (Finset.mem_filter.mp he).1⟩
  obtain ⟨x, hx, hbound⟩ := top ha e.1
  have hpos := positive ha hbound he
  obtain ⟨d, hdA, hp⟩ := split_pin ha hs hx
  obtain ⟨f, hfB, hf⟩ := match_card hd.2 hdA
  obtain ⟨g, _, hg⟩ := match_card hd.1.symm hfB
  refine ⟨x, hpos, hx, from_pin hb (e := f) hpos ?_ (by rwa [hf])⟩
  intro y hy
  exact del_bound ha hbound g y (by rwa [hg])

end GraphPolynomial
