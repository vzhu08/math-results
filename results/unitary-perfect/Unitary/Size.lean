module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Unitary.Size

def succProd (xs : List ℕ) : ℕ := (xs.map Nat.succ).prod

private theorem upper (xs : List ℕ) (c : ℕ) (hc : ∀ x ∈ xs, c ≤ x) :
    (c+1)*succProd xs ≤ (c+1)*xs.prod + xs.length*succProd xs := by
  induction xs with
  | nil => simp [succProd]
  | cons x xs ih =>
    have hx := hc x (by simp)
    have h := ih (fun y hy => hc y (by simp [hy]))
    have eq : succProd (x :: xs) = (x+1)*succProd xs := by simp [succProd]
    rw [eq, List.length_cons, List.prod_cons]
    calc
      _ = x*((c+1)*succProd xs) + (c+1)*succProd xs := by ring
      _ ≤ x*((c+1)*xs.prod + xs.length*succProd xs) + (x+1)*succProd xs :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h)
          (Nat.mul_le_mul_right _ (Nat.succ_le_succ hx))
      _ ≤ _ := by
        conv => rhs; rw [show (c+1)*(x*xs.prod) + (xs.length+1)*((x+1)*succProd xs) =
          x*((c+1)*xs.prod + xs.length*succProd xs) + (x+1)*succProd xs +
          xs.length * succProd xs by ring]
        omega

private theorem lower (xs : List ℕ) : xs.prod ≤ succProd xs := by
  induction xs with
  | nil => simp [succProd]
  | cons x xs ih =>
    simp only [List.prod_cons, succProd, List.map_cons] at *
    exact Nat.mul_le_mul (Nat.le_succ _) ih

/-- Both tests for the least remaining component, in cross-multiplied form. -/
theorem interval {xs : List ℕ} {c u b : ℕ} (hc : ∀ x ∈ xs, c ≤ x)
    (hp : 0 < xs.prod)
    (balance : u*(c::xs).prod = b*succProd (c::xs)) :
    b*(c+1) ≤ u*c ∧ (c+1)*u ≤ (c+1)*b + (xs.length+1)*u := by
  have eq : succProd (c :: xs) = (c+1)*succProd xs := by simp [succProd]
  have h := upper (c::xs) c (by simp_all)
  rw [List.prod_cons, eq] at balance
  have hpos : 0 < succProd xs := lt_of_lt_of_le hp (lower xs)
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ ≤ b*(c+1)*succProd xs := Nat.mul_le_mul_left _ (lower xs)
      _ = _ := by rw [mul_assoc, ← balance, mul_assoc]
  · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos c) hpos)
    rw [Nat.succ_eq_add_one]
    rw [eq, List.length_cons, List.prod_cons] at h
    calc
      _ = u*((c+1)*((c+1)*succProd xs)) := by ring
      _ ≤ u*((c+1)*(c*xs.prod) + (xs.length+1)*((c+1)*succProd xs)) :=
        Nat.mul_le_mul_left _ h
      _ = (c+1)*(u*(c*xs.prod)) + (xs.length+1)*u*((c+1)*succProd xs) := by ring
      _ = _ := by rw [balance]; ring

/-- The reduced denominator must be supplied, and an assigned successor
can only draw on remaining supplies. -/
theorem slack {u b d s : ℕ} (hb : 0 < b) (cop : Nat.Coprime b u)
    (eq : u*d = b*s) : ∃ k, d = b*k ∧ s = u*k := by
  have h : b ∣ u*d := ⟨s,eq⟩
  obtain ⟨k, hk⟩ := cop.dvd_of_dvd_mul_left h
  refine ⟨k,hk,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hb
  rw [← eq, hk]
  ring

end Unitary.Size
