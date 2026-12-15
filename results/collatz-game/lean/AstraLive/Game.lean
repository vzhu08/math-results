import Mathlib.Tactic.Ring

namespace GamePeak

def strip (x : ℕ) : ℕ :=
  if 0 < x ∧ x % 2 = 0 then strip (x / 2) else x
termination_by x

def U (x : ℕ) := strip (3 * x - 1)
def V (x : ℕ) := strip (3 * x + 1)

/-- A finite proof of a loss (false) or win (true). From an odd positive
    root all moves lead to odd positive positions. -/
inductive Verdict : Bool → ℕ → Prop
  | one : Verdict false 1
  | winU {x} : 1 < x → Verdict false (U x) → Verdict true x
  | winV {x} : 1 < x → Verdict false (V x) → Verdict true x
  | loss {x} : 1 < x → Verdict true (U x) → Verdict true (V x) → Verdict false x

/-- All expanded positions must be at most cap. The third index d is
    the remaining depth budget. A strictly smaller certified position
    than the original root is available immediately at any depth. -/
inductive Tree (root cap : ℕ) : ℕ → Bool → ℕ → Prop
  | known {x d b} : x < root → Verdict b x → Tree root cap d b x
  | one {d} : Tree root cap d false 1
  | winU {x d} : 1 < x → x ≤ cap →
      Tree root cap d false (U x) → Tree root cap (d+1) true x
  | winV {x d} : 1 < x → x ≤ cap →
      Tree root cap d false (V x) → Tree root cap (d+1) true x
  | loss {x d} : 1 < x → x ≤ cap → Tree root cap d true (U x) →
      Tree root cap d true (V x) → Tree root cap (d+1) false x

def Requires (x minPeak minDepth : ℕ) : Prop :=
  ∀ {cap d b}, Tree x cap d b x → minPeak ≤ cap ∧ minDepth ≤ d

end GamePeak
