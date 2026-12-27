import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open Finset

namespace Amrr

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma finite_geom (N : ℕ) (z : R) :
    (∑ k ∈ range (N+1), z ^ k) * (1-z) = 1-z^(N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ z (N+1)]
    ring

private def upper (f : Fin n → Fin n → R) :=
  ∏ i, ∏ j ∈ univ.filter (fun j => i < j), f i j

private lemma reverse_upper (f : Fin n → Fin n → R) :
    (∏ j, ∏ i ∈ univ.filter (fun i => i < j), f i j) = upper f := by
  simp only [upper, prod_filter]
  exact Finset.prod_comm

private lemma upper_mul (a b c d : Fin n → Fin n → R)
    (h : ∀ i j, a i j * b i j = c i j * d i j) :
    upper a * upper b = upper c * upper d := by
  unfold upper
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => h i j

end Amrr

theorem Amrr.regroup (n N : ℕ) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    let geom := fun z : MvPolynomial (Fin n) ℤ => ∑ k ∈ Finset.range (N + 1), z ^ k
    let ker := (∏ i : Fin n, geom (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * geom (x i * x j)
    let target := (∏ i : Fin n, (1 + x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * (1 + x j + x i * x j)
    let err := (∏ i : Fin n, (1 - x i ^ (N + 1))) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (1 - (x i * x j) ^ (N + 1))
    let a := fun i => 1 + x i + x i ^ 2
    ker * (∏ j : Fin n, ((1 - x j ^ 2) *
      ∏ i ∈ Finset.univ.filter (fun i => i < j), (a j - x j ^ 2 * a i))) =
      target * err := by
  intro x geom ker target err a
  have hg (z : MvPolynomial (Fin n) ℤ) :
      geom z * (1-z) = 1-z^(N+1) := Amrr.finite_geom N z
  have hsingle : (∏ i, geom (x i)) * (∏ i, (1-x i^2)) =
      (∏ i, (1+x i)) * (∏ i, (1-x i^(N+1))) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← hg]
    ring
  let f := fun i j => (x j-x i)*geom (x i*x j)
  let g := fun i j => a j - x j^2 * a i
  let h := fun i j => (x j-x i)*(1+x j+x i*x j)
  let e := fun i j => 1-(x i*x j)^(N+1)
  have hpair : Amrr.upper f * Amrr.upper g = Amrr.upper h * Amrr.upper e := by
    refine Amrr.upper_mul f g h e ?_
    intro i j
    have hfac : g i j = (1-x i*x j)*(1+x j+x i*x j) := by
      dsimp only [g, a]
      ring
    rw [hfac]
    dsimp only [f, h, e]
    rw [← hg]
    ring
  rw [prod_mul_distrib, Amrr.reverse_upper g]
  change ((∏ i, geom (x i)) * Amrr.upper f) * ((∏ i, (1-x i^2)) * Amrr.upper g) =
    ((∏ i, (1+x i)) * Amrr.upper h) * ((∏ i, (1-x i^(N+1))) * Amrr.upper e)
  rw [mul_mul_mul_comm, hsingle, hpair, mul_mul_mul_comm]
