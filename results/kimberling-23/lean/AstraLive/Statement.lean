import Mathlib.Algebra.LinearRecurrence
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Logic.Encodable.Pi

namespace SpecialNumbers

/-- The question with positive integer indices, an infinite subsequence
and arbitrary complex constant coefficients. -/
def Special (r : ℝ) : Prop :=
  ∃ N : ℕ → ℤ, (∀ n, 0 < N n) ∧ StrictMono N ∧
    ∃ E : LinearRecurrence ℂ, 0 < E.order ∧
      E.IsSolution (fun n => (⌊r * N n⌋ : ℂ))

/-- Finite integer data, listed via the standard encoding of pairs,
dependent pairs and vectors. -/
abbrev Data := Σ d : ℕ, (Fin d → ℤ) × (Fin d → ℤ)

def unpack (j : ℕ) : Data :=
  (Encodable.decode j : Option Data).getD ⟨0, 0, 0⟩

def term (j i : ℕ) : ℤ :=
  let C := unpack j
  let E : LinearRecurrence ℤ := ⟨C.1, C.2.1⟩
  E.mkSol C.2.2 i

def radius (m : ℕ) : ℤ := 2 ^ m

def modulus (m : ℕ) : ℤ := radius m * radius m

def residue (m : ℕ) (X u : ℤ) : ℤ := (-X * u) % modulus m

/-- One finite test using X (the first 2m bits) and the sign s. -/
def checkAt (s X : ℤ) (m j i : ℕ) : Bool :=
  let u := term j i
  let v := residue m X u
  decide (2 ≤ s*u ∧ s*u < s*term j (i+1) ∧
    (|u| ≤ radius m → v ≤ X + radius m + 1 ∨ modulus m - radius m ≤ v))

def passes (s X : ℤ) (m j : ℕ) : Bool :=
  (List.range (m+1)).all (checkAt s X m j)

def stage (s X : ℤ) (m : ℕ) : ℕ :=
  ((List.range (m+1)).find? (passes s X m)).getD (m+1)

noncomputable def bits (x : ℝ) (m : ℕ) : ℤ := ⌊(modulus m : ℝ) * x⌋

/-- Only the sign and a finite string of binary digits enter each stage. -/
def BoundedDigits (s : ℤ) (x : ℝ) : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, stage s (bits x m) m ≤ B

noncomputable def sign (r : ℝ) : ℤ := if 0 < r then 1 else -1

end SpecialNumbers
