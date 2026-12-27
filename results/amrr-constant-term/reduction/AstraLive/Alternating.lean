import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.CommRing

open Finset

namespace Amrr

variable {n : ℕ} {R : Type*} [CommRing R]

private def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun p => p.1 < p.2)

private lemma triangular (F : Fin n → Fin n → R) :
    (∏ a, ∏ b ∈ univ.filter (fun b => a < b), F a b) =
    ∏ p ∈ upperPairs n, F p.1 p.2 := by
  simp only [upperPairs, prod_filter, Fintype.prod_prod_type]

/-- Swap the two variable labels and then restore the order of each pair. -/
private def relabel (i j : Fin n) (p : Fin n × Fin n) : Fin n × Fin n :=
  let s := Equiv.swap i j
  if s p.1 < s p.2 then (s p.1, s p.2) else (s p.2, s p.1)

private lemma relabel_mem (i j : Fin n) (p : Fin n × Fin n) (hp : p ∈ upperPairs n) :
    relabel i j p ∈ upperPairs n := by
  simp only [upperPairs, mem_filter, mem_univ, true_and] at hp ⊢
  dsimp only [relabel]
  split
  · assumption
  · rename_i h
    exact lt_of_le_of_ne (le_of_not_gt h) ((Equiv.swap i j).injective.ne hp.ne).symm

private lemma relabel_twice (i j : Fin n) (p : Fin n × Fin n) (hp : p ∈ upperPairs n) :
    relabel i j (relabel i j p) = p := by
  obtain ⟨a, b⟩ := p
  have hab : a < b := (mem_filter.mp hp).2
  by_cases h : Equiv.swap i j a < Equiv.swap i j b
  · simp [relabel, h, hab]
  · simp [relabel, h, not_lt.mpr hab.le]

private lemma swap_symmetric (F : Fin n → Fin n → R) (hs : ∀ a b, F a b = F b a)
    (i j : Fin n) :
    (∏ a, ∏ b ∈ univ.filter (fun b => a < b), F (Equiv.swap i j a) (Equiv.swap i j b)) =
      ∏ a, ∏ b ∈ univ.filter (fun b => a < b), F a b := by
  rw [triangular, triangular]
  refine prod_bij' (fun p _ => relabel i j p) (fun p _ => relabel i j p)
    (relabel_mem i j) (relabel_mem i j) (relabel_twice i j) (relabel_twice i j) ?_
  intro p _
  dsimp only [relabel]
  split
  · rfl
  · exact hs _ _

private lemma swap_vandermonde (x : Fin n → R) {i j : Fin n} (h : i ≠ j) :
    (∏ a, ∏ b ∈ univ.filter (fun b => a < b),
      (x (Equiv.swap i j b) - x (Equiv.swap i j a))) =
      -(∏ a, ∏ b ∈ univ.filter (fun b => a < b), (x b - x a)) := by
  have hu (a : Fin n) : univ.filter (fun b => a < b) = Ioi a := by
    ext b
    simp
  simp only [hu]
  rw [← Matrix.det_vandermonde (fun a => x (Equiv.swap i j a)), ← Matrix.det_vandermonde x]
  have hm : Matrix.vandermonde (fun a => x (Equiv.swap i j a)) =
      (Matrix.vandermonde x).submatrix (Equiv.swap i j) id := rfl
  rw [hm, Matrix.det_permute, Equiv.Perm.sign_swap h]
  simp

end Amrr

theorem Amrr.alternating (n N : ℕ) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    let geom := fun z : MvPolynomial (Fin n) ℤ => ∑ k ∈ Finset.range (N + 1), z ^ k
    let ker := (∏ i : Fin n, geom (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * geom (x i * x j)
    ∀ i j : Fin n, i ≠ j → MvPolynomial.rename (Equiv.swap i j) ker = -ker := by
  intro x geom ker i j hij
  have hx (a : Fin n) : MvPolynomial.rename (Equiv.swap i j) (x a) = x (Equiv.swap i j a) :=
    MvPolynomial.rename_X _ _
  have hg (z : MvPolynomial (Fin n) ℤ) :
      MvPolynomial.rename (Equiv.swap i j) (geom z) =
      geom (MvPolynomial.rename (Equiv.swap i j) z) := by
    simp only [geom, map_sum, map_pow]
  have hsingle := Equiv.prod_comp (Equiv.swap i j) (fun a => geom (x a))
  have hpair := Amrr.swap_symmetric (fun a b => geom (x a * x b))
    (fun a b => by rw [mul_comm]) i j
  simp only [ker, map_mul, map_prod, map_sub, hg, hx, prod_mul_distrib]
  rw [hsingle, hpair, Amrr.swap_vandermonde x hij]
  simp
