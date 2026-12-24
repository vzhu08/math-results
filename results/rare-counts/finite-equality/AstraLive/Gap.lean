import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

noncomputable def distinctPairMass {k : ℕ} (s : Fin k → ℝ) : ℝ :=
  ((∑ i, s i)^2 - ∑ i, (s i)^2) / 2

noncomputable def gap {k : ℕ} (d u : ℝ) (s : Fin k → ℝ) : ℝ :=
  d*u - distinctPairMass s

noncomputable def edgePenalty {k : ℕ} (x y : Fin k → ℝ) (z : ℝ) : ℝ :=
  z^2 + z*(∑ i, (x i+y i)) + (∑ i, x i*y i) +
    distinctPairMass x + distinctPairMass y

theorem distinct_pair_mass_zero (k : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 ≤ s i) :
    0 ≤ distinctPairMass s ∧
      (distinctPairMass s = 0 ↔ ∀ i j, i ≠ j → s i * s j = 0) := by
  have he :
      2 * distinctPairMass s =
        ∑ i, ∑ j ∈ univ.erase i, s i * s j := by
    unfold distinctPairMass
    rw [show (∑ i, s i)^2 = ∑ i, ∑ j, s i * s j by
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]]
    have hdiag :
        (∑ i, ∑ j, s i * s j) - (∑ i, (s i)^2) =
          ∑ i, ∑ j ∈ univ.erase i, s i * s j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := Finset.sum_erase_add univ (fun j => s i * s j)
        (Finset.mem_univ i)
      rw [sq]
      exact sub_eq_iff_eq_add.mpr hi.symm
    rw [hdiag]
    ring
  have hn (i : Fin k) : 0 ≤ ∑ j ∈ univ.erase i, s i * s j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hs i) (hs j)
  have ht : 0 ≤ ∑ i, ∑ j ∈ univ.erase i, s i * s j :=
    Finset.sum_nonneg fun i _ => hn i
  constructor
  · linarith
  · constructor
    · intro h i j hij
      have hall : (∑ i, ∑ j ∈ univ.erase i, s i * s j) = 0 := by
        linarith
      have hi : (∑ j ∈ univ.erase i, s i * s j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hall i
          (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hs i) (hs j))).mp hi j
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    · intro h
      have hall : (∑ i, ∑ j ∈ univ.erase i, s i * s j) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j hj
        exact h i j (Ne.symm (Finset.mem_erase.mp hj).1)
      linarith

theorem gap_section_identity (k : ℕ) (p d u z : ℝ) (s x y : Fin k → ℝ) :
    let d1 := d - (∑ i, x i) - z
    let u1 := u + (∑ i, y i) + z
    let s1 := fun i => s i + x i - y i
    gap ((1-p)*d+p*d1) ((1-p)*u+p*u1) (fun i => (1-p)*s i+p*s1 i) =
      (1-p)*gap d u s + p*gap d1 u1 s1 + p*(1-p)*edgePenalty x y z := by
  dsimp only
  have hsq :
      (∑ i, ((1-p)*s i+p*(s i+x i-y i))^2) =
        (1-p)*(∑ i, (s i)^2) +
        p*(∑ i, (s i+x i-y i)^2) -
        p*(1-p)*((∑ i, (x i)^2) + (∑ i, (y i)^2) -
          2*(∑ i, x i*y i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum :
      (∑ i, ((1-p)*s i+p*(s i+x i-y i))) =
        (1-p)*(∑ i, s i) +
          p*((∑ i, s i)+(∑ i, x i)-(∑ i, y i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold gap distinctPairMass edgePenalty
  unfold distinctPairMass
  rw [hsq, hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  ring

theorem gap_section_equality (k : ℕ) (p d u z : ℝ) (s x y : Fin k → ℝ)
    (hp : 0 < p) (hp' : p < 1) (hz : 0 ≤ z)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h0 : 0 ≤ gap d u s)
    (h1 : 0 ≤ gap (d-(∑ i,x i)-z) (u+(∑ i,y i)+z) (fun i => s i+x i-y i)) :
    let d1 := d - (∑ i, x i) - z
    let u1 := u + (∑ i, y i) + z
    let s1 := fun i => s i + x i - y i
    let H := gap ((1-p)*d+p*d1) ((1-p)*u+p*u1) (fun i => (1-p)*s i+p*s1 i)
    0 ≤ H ∧ (H = 0 ↔ gap d u s = 0 ∧ gap d1 u1 s1 = 0 ∧ z = 0 ∧
      (∀ i, x i*y i = 0) ∧ (∀ i j, i ≠ j → x i*x j = 0) ∧
      (∀ i j, i ≠ j → y i*y j = 0)) := by
  dsimp only
  have hid := gap_section_identity k p d u z s x y
  dsimp only at hid
  rw [hid]
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hpq : 0 < p*(1-p) := mul_pos hp hq
  obtain ⟨hmx, hex⟩ := distinct_pair_mass_zero k x hx
  obtain ⟨hmy, hey⟩ := distinct_pair_mass_zero k y hy
  have hxy : 0 ≤ ∑ i, x i*y i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  have hadd : 0 ≤ ∑ i, (x i+y i) :=
    Finset.sum_nonneg fun i _ => add_nonneg (hx i) (hy i)
  have hzadd : 0 ≤ z*(∑ i, (x i+y i)) := mul_nonneg hz hadd
  have hzsq : 0 ≤ z^2 := sq_nonneg z
  have he : 0 ≤ edgePenalty x y z := by
    unfold edgePenalty
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg hzsq hzadd) hxy)
      hmx) hmy
  have ha := mul_nonneg hq.le h0
  have hb := mul_nonneg hp.le h1
  have hc := mul_nonneg hpq.le he
  constructor
  · exact add_nonneg (add_nonneg ha hb) hc
  · constructor
    · intro h
      have ha0 : (1-p)*gap d u s = 0 := by
        linarith only [ha, hb, hc, h]
      have hb0 :
          p*gap (d-(∑ i,x i)-z) (u+(∑ i,y i)+z)
            (fun i => s i+x i-y i) = 0 := by
        linarith only [ha, hb, hc, h]
      have hc0 : p*(1-p)*edgePenalty x y z = 0 := by
        linarith only [ha, hb, hc, h]
      have hg0 := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt hq)
      have hg1 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt hp)
      have he0 := (mul_eq_zero.mp hc0).resolve_left (ne_of_gt hpq)
      unfold edgePenalty at he0
      have hz2 : z^2 = 0 := by
        linarith only [he0, hzsq, hzadd, hxy, hmx, hmy]
      have hz0 : z = 0 := by
        rw [sq] at hz2
        exact (mul_eq_zero.mp hz2).elim id id
      have hxy0 : (∑ i, x i*y i) = 0 := by
        linarith only [he0, hzsq, hzadd, hxy, hmx, hmy]
      have hmx0 : distinctPairMass x = 0 := by
        linarith only [he0, hzsq, hzadd, hxy, hmx, hmy]
      have hmy0 : distinctPairMass y = 0 := by
        linarith only [he0, hzsq, hzadd, hxy, hmx, hmy]
      refine ⟨hg0, hg1, hz0, ?_, hex.mp hmx0, hey.mp hmy0⟩
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hx j) (hy j))).mp hxy0 i
          (Finset.mem_univ i)
    · rintro ⟨hg0, hg1, hz0, hxy0, hxx0, hyy0⟩
      have hmx0 := hex.mpr hxx0
      have hmy0 := hey.mpr hyy0
      have hsum0 : (∑ i, x i*y i) = 0 :=
        Finset.sum_eq_zero fun i _ => hxy0 i
      rw [hg0, hg1]
      unfold edgePenalty
      rw [hmx0, hmy0, hsum0, hz0]
      ring

end StrongFKG
