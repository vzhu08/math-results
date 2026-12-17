import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp

open Topology

namespace URec

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Path := ℕ → V

def pin : V := ((1, 0), (1, 0))
def mul (c : ℂ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (c.re * x.1 - c.im * x.2, c.re * x.2 + c.im * x.1)
def scale (c : ℂ) (x : V) : V := (mul c x.1, mul c x.2)
noncomputable def eps (q : ℕ) : ℝ := 1 / ((q : ℝ) + 1)

def Syndetic (P : ℕ → Prop) : Prop :=
  ∃ g : ℕ, ∀ m : ℕ, ∃ i : Fin (g+1), P (m+i.val)

def hit (w : ℕ → ℂ) (z : Path) (q n : ℕ) : Prop :=
  ∀ j : Fin (q+1), dist (scale (w n) (z (n+j.val))) (z j.val) ≤ eps q

def Weighted (w : ℕ → ℂ) (z : Path) : Prop :=
  ∀ q, Syndetic (hit w z q)

def Returned (z : Path) : Prop :=
  ∀ p, Syndetic (fun n => dist (z n) pin < eps p)

def level (w : ℕ → ℂ) (p : ℕ) (g h : ℕ → ℕ) (N : ℕ) (z : Path) : Prop :=
  z 0 = pin ∧
  (∀ q ≤ N, ∀ m ≤ N, ∃ i : Fin (g q+1), hit w z q (m+i.val)) ∧
  (∀ L ≤ N, ∀ i : Fin (L+1), eps p ≤ dist (z (h L + i.val)) pin)

def box (B : ℕ → ℕ) : Set Path :=
  Set.pi Set.univ (fun j => Metric.closedBall (0 : V) (B j : ℝ))

def Obstruction (w : ℕ → ℂ) : Prop :=
  ∃ (p : ℕ) (B g h : ℕ → ℕ), ∀ N, ∃ z ∈ box B, level w p g h N z

def WRec {X : Type} [TopologicalSpace X] [SMul ℂ X]
    (w : ℕ → ℂ) (T : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, Syndetic (fun n => w n • T^[n] x ∈ U)

def Recurs {X : Type} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, Syndetic (fun n => T^[n] x ∈ U)

def Detects {X : Type} [TopologicalSpace X] [SMul ℂ X] (x : X) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ (F : X → V) (p : ℕ), Continuous F ∧ F x = pin ∧
    (∀ (c : ℂ) y, F (c • y) = scale c (F y)) ∧
    ∀ y, dist (F y) pin < eps p → y ∈ U

abbrev Space := ℕ → ℂ × ℂ
def shift (x : Space) : Space := fun j => x (j+1)

end URec
