import Mathlib.Data.Real.Basic

namespace TreeSurvival

noncomputable section
open scoped Classical

universe u

abbrev Event (ι : Type u) := (ι → Bool) → Prop

variable {ι : Type u}

def setBit (x : ι → Bool) (i : ι) (b : Bool) : ι → Bool :=
  fun k => if k = i then b else x k

def fixBit (i : ι) (b : Bool) (A : Event ι) : Event ι :=
  fun x => A (setBit x i b)

def mix (p a b : ℝ) : ℝ := (1 - p) * a + p * b

-- Independent Bernoulli sampling on the finite support of xs.
-- If an index occurs repeatedly, its first draw determines its value.
def prob (p : ℝ) : List ι → Event ι → ℝ
  | [], A => if A (fun _ => false) then 1 else 0
  | i :: xs, A =>
      mix p (prob p xs (fixBit i false A)) (prob p xs (fixBit i true A))

def Increasing (A : Event ι) : Prop :=
  ∀ x y : ι → Bool, (∀ k, x k = true → y k = true) → A x → A y

def Ignores (i : ι) (A : Event ι) : Prop :=
  ∀ x y : ι → Bool, (∀ k, k ≠ i → x k = y k) → (A x ↔ A y)

def gate (i : ι) (A : Event ι) : Event ι :=
  fun x => x i = true ∧ A x

def unionBound (a b : ℝ) : ℝ := 1 - (1 - a) * (1 - b)

inductive Tree (ι : Type u) : ℕ → Type u where
  | leaf : Tree ι 0
  | fork {n : ℕ} (i : ι) (l : Tree ι n) (j : ι) (r : Tree ι n) :
      Tree ι (n + 1)

def Avoids (k : ι) : {n : ℕ} → Tree ι n → Prop
  | _, .leaf => True
  | _, .fork i l j r => i ≠ k ∧ j ≠ k ∧ Avoids k l ∧ Avoids k r

-- Each incoming label is excluded only from its own descendant tree.
def Good (xs : List ι) : {n : ℕ} → Tree ι n → Prop
  | _, .leaf => True
  | _, .fork i l j r =>
      i ∈ xs ∧ j ∈ xs ∧ Avoids i l ∧ Avoids j r ∧ Good xs l ∧ Good xs r

def survives : {n : ℕ} → Tree ι n → Event ι
  | _, .leaf => fun _ => True
  | _, .fork i l j r => fun x => gate i (survives l) x ∨ gate j (survives r) x

def s (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 - (1 - p * s p n) ^ 2

end

end TreeSurvival
