import AstraLive.Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh
def ev (N : ℕ) (q : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, q i * x ^ ((i.val + 1)^2 - 1)
def Haar (N : ℕ) : Prop :=
  ∀ x : Fin N → ℝ, StrictMono x → ∀ q : Fin N → ℝ, (∀ i, ev N q (x i) = 0) → q = 0
def NoDip (N : ℕ) : Prop :=
  ∀ (x : Fin N → ℝ) (q : Fin N → ℝ) (t b v : ℝ), StrictMono x → t < b → b < v →
    (∀ i, x i < t ∨ v < x i) →
    (∀ i, 0 < (-1 : ℝ) ^ (if x i < t then
      (Finset.univ.filter (fun j : Fin N => x i < x j ∧ x j < t)).card
      else (Finset.univ.filter (fun j : Fin N => v < x j ∧ x j < x i)).card) * ev N q (x i)) →
    min (ev N q t) (ev N q v) ≤ ev N q b
end HeatBoundary.Mesh
