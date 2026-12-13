module

public import Crossings.BridgeTree
public import Crossings.Bounded
public import Crossings.Count

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph Finset

/-- A finite tree with a distinguished vertex. -/
structure RT where
  V : Type
  fin : Fintype V
  G : SimpleGraph V
  v : V
  tree : G.IsTree

attribute [instance] RT.fin

namespace RT

def size (t : RT) := Fintype.card t.V
def R (t : RT) := rooted t.G t.v
def U (t : RT) := C t.G
def safe (t : RT) (m : ℕ) := Bound t.G t.v m

def leaf : RT := ⟨Unit, inferInstance, ⊥, (), Connected.of_subsingleton, isAcyclic_bot⟩

def link (s t : RT) : RT :=
  ⟨s.V ⊕ t.V, inferInstance, bridge s.G t.G s.v t.v, .inl s.v,
    bridge_tree s.G t.G s.v t.v s.tree t.tree⟩

@[simp] theorem size_leaf : leaf.size = 1 := by
  change Fintype.card Unit = 1
  simp

@[simp] theorem size_link (s t : RT) : (s.link t).size = s.size + t.size :=
  Fintype.card_sum

theorem safe_leaf (n : ℕ) : leaf.safe n := by
  change Bound (⊥ : SimpleGraph Unit) () n
  simp [Bound]

theorem safe.mono {t : RT} {m n : ℕ} (h : t.safe m) (hm : m ≤ n) : t.safe n :=
  ⟨le_trans h.1 hm, h.2⟩

theorem safe.link {s t : RT} {n : ℕ} (h : s.safe n) (h' : t.safe 3) :
    (s.link t).safe (n+1) := bridge_bound h h'

@[simp] theorem R_link (s t : RT) (x : ℝ) :
    (s.link t).R x = s.R x * (1 + t.R x) := rooted_bridge _ _ _ _ _

@[simp] theorem U_link (s t : RT) (x : ℝ) :
    (s.link t).U x = s.U x + t.U x + s.R x * t.R x := C_bridge _ _ _ _ _

@[simp] theorem R_leaf (x : ℝ) : leaf.R x = x := by
  classical
  change rooted (⊥ : SimpleGraph Unit) () x = x
  have he : (univ : Finset Unit).powerset = {∅, {()}} := by decide
  let _ : Nonempty (↑({()} : Finset Unit) : Set Unit) := ⟨⟨(), by simp⟩⟩
  have hc : ((⊥ : SimpleGraph Unit).induce (↑({()} : Finset Unit) : Set Unit)).Connected :=
    Connected.of_subsingleton
  rw [rooted, he, sum_insert (by simp), sum_singleton, atRoot_empty]
  simp only [atRoot, mem_singleton, ite_eq_left, term, hc, card_singleton, pow_one, zero_add]

/-- A path with n edges rooted at its first vertex. -/
def stick : ℕ → RT
  | 0 => leaf
  | n+1 => leaf.link (stick n)

/-- Attach a path with n new vertices to the root. -/
def arm (s : RT) : ℕ → RT
  | 0 => s
  | n+1 => s.link (stick n)

theorem safe_stick (n : ℕ) : (stick n).safe 3 := by
  induction n with
  | zero => exact safe_leaf 3
  | succ n ih => exact (safe_leaf 2).link ih

theorem safe.arm {s : RT} {m : ℕ} (h : s.safe m) (n : ℕ) :
    (s.arm n).safe (m+1) := by
  cases n with
  | zero => exact h.mono (by omega)
  | succ n => exact h.link (safe_stick n)

@[simp] theorem size_stick (n : ℕ) : (stick n).size = n+1 := by
  induction n with
  | zero => exact size_leaf
  | succ n ih => rw [stick, size_link, size_leaf, ih]; omega

@[simp] theorem size_arm (s : RT) (n : ℕ) : (s.arm n).size = s.size + n := by
  cases n <;> simp [arm]

def geo (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + x * geo x n

theorem geo_diff (x : ℝ) (n : ℕ) : geo x (n+1) - geo x n = x^(n+1) := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo, pow_succ x (n+1), ← ih]
    conv_lhs => rhs; rw [geo]
    ring

@[simp] theorem R_stick (n : ℕ) (x : ℝ) : (stick n).R x = x * geo x n := by
  induction n <;> simp [stick, geo, *]

@[simp] theorem R_arm (s : RT) (n : ℕ) (x : ℝ) : (s.arm n).R x = s.R x * geo x n := by
  cases n <;> simp [arm, geo]

def unrootedPath (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (stick n).U x

@[simp] theorem U_arm (s : RT) (n : ℕ) (x : ℝ) :
    (s.arm n).U x = s.U x + unrootedPath x n + s.R x * (geo x n - 1) := by
  cases n <;> simp [arm, geo, unrootedPath]

end RT
end Crossings
