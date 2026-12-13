module

public import Crossings.RootedTree
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Crossings
open RT

/-- Matching rooted subtree counts make a pair interchangeable as a branch. -/
def TwinGap (f : ℝ → ℝ) : Prop :=
  ∃ t u : RT, t.safe 3 ∧ u.safe 3 ∧ t.size = u.size ∧
    (∀ x, t.R x = u.R x) ∧ ∀ x, t.U x - u.U x = f x

namespace TwinGap
variable {f g : ℝ → ℝ}

theorem zero : TwinGap (fun _ => 0) :=
  ⟨leaf, leaf, safe_leaf _, safe_leaf _, rfl, fun _ => rfl, fun _ => sub_self _⟩

theorem add (hf : TwinGap f) (hg : TwinGap g) : TwinGap (fun x => f x + g x) := by
  obtain ⟨t, u, ts, us, e, hr, hu⟩ := hf
  obtain ⟨a, b, sa, sb, e', hr', hu'⟩ := hg
  refine ⟨(leaf.link t).link a, (leaf.link u).link b, ((safe_leaf 1).link ts).link sa,
    ((safe_leaf 1).link us).link sb, ?_, ?_, ?_⟩
  · simp [e, e']
  · intro x
    simp only [R_link, hr, hr']
  · intro x
    simp only [U_link, R_link, hr, hr', ← hu x, ← hu' x]
    ring

theorem neg (hf : TwinGap f) : TwinGap (fun x => -f x) := by
  obtain ⟨t, u, ts, us, e, hr, hu⟩ := hf
  exact ⟨u, t, us, ts, e.symm, fun x => (hr x).symm, fun x => by simp [← hu x]⟩

theorem copies (a : TwinGap f) (n : ℕ) : TwinGap (fun x => (n : ℝ) * f x) := by
  induction n with
  | zero => simpa using zero
  | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul] using ih.add a

theorem scale (a : TwinGap f) (z : ℤ) : TwinGap (fun x => (z : ℝ) * f x) := by
  cases z with
  | ofNat n => simpa using a.copies n
  | negSucc n => simpa only [Int.cast_negSucc, Nat.cast_succ, neg_mul] using (a.copies (n + 1)).neg

theorem pad (a : TwinGap f) (m : ℕ) :
    ∃ t u : RT, t.safe 3 ∧ u.safe 3 ∧ m ≤ t.size ∧ t.size = u.size ∧
      (∀ x, t.R x = u.R x) ∧ ∀ x, t.U x - u.U x = f x := by
  obtain ⟨t, u, ts, us, e, hr, hu⟩ := a
  refine ⟨(leaf.arm m).link t, (leaf.arm m).link u, ((safe_leaf 1).arm m).link ts,
    ((safe_leaf 1).arm m).link us, ?_, ?_, ?_, ?_⟩
  · simp only [size_link, size_arm, size_leaf]
    omega
  · simp [e]
  · intro x
    simp only [R_link, hr]
  · intro x
    rw [U_link, U_link, hr, ← hu]
    ring

end TwinGap

/-- With j = i = 0 these are Bartha's seven-vertex rooted trees. -/
def leftTree (j i : ℕ) : RT :=
  (leaf.arm (j+1)).link ((leaf.arm (j+1)).link (((leaf.arm (j+2)).arm j).arm i))

def rightTree (j i : ℕ) : RT :=
  (leaf.arm (j+2)).link ((leaf.arm j).link (((leaf.arm (j+1)).arm (j+1)).arm i))

def factor (j : ℕ) (x : ℝ) : ℝ := geo x (j+2)^2 * geo x j - geo x (j+1)^3

theorem twins_root (j i : ℕ) (x : ℝ) : (leftTree j i).R x = (rightTree j i).R x := by
  simp only [leftTree, rightTree, R_link, R_arm, R_leaf, geo]
  ring

theorem twins_gap (j i : ℕ) :
    TwinGap (fun x => geo x (j+2) - geo x (j+1) +
      x * geo x i * factor j x) := by
  refine ⟨leftTree j i, rightTree j i, ?_, ?_, ?_, twins_root j i, fun x => ?_⟩
  · exact ((safe_leaf 1).arm _).link (((safe_leaf 1).arm _).link ((((safe_leaf 0).arm _).arm _).arm _))
  · exact ((safe_leaf 1).arm _).link
      (((safe_leaf 1).arm _).link ((((safe_leaf 0).arm _).arm _).arm _))
  · simp only [leftTree, rightTree, size_link, size_arm, size_leaf]
    omega
  · simp only [leftTree, rightTree, U_link, R_link, U_arm, R_arm, R_leaf, factor, geo]
    ring

theorem step_gap (j n : ℕ) : TwinGap (fun x => x^(n+2) * factor j x) := by
  have h := (twins_gap j (n+1)).add (twins_gap j n).neg
  convert h using 1
  funext x
  rw [show geo x (n+1) = x^(n+1) + geo x n from sub_eq_iff_eq_add.mp (geo_diff x n)]
  ring

end Crossings
