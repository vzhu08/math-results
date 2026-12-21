import AstraLive.PalmModel
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
open Finset
namespace Colour
variable {V I : Type} [DecidableEq V] [Fintype I] {c : ℕ}

open scoped Classical in
def same (e : Finset V) (x : V → Fin c) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, x u = x v

open scoped Classical in
def hits (E : I → Finset V) (x : V → Fin c) :=
  univ.filter fun i => same (E i) x

def paint (E : I → Finset V) (a : I → V) (i : I) (x : V → Fin c) : V → Fin c :=
  fun v => if v ∈ E i then x (a i) else x v

def prob (c : ℕ) (e : Finset V) : ℝ := 1 / (c:ℝ)^(e.card-1)
def rate (c : ℕ) (E : I → Finset V) (i : I) := prob c (E i)
def degree (E : I → Finset V) (q : I → ℝ) (v : V) := ∑ i with v ∈ E i, q i
def excess [DecidableEq I] (c : ℕ) (E : I → Finset V) (q : I → ℝ) (i j : I) :=
  if i = j then 0 else q i * q j * ((c:ℝ)^((E i ∩ E j).card-1) - 1)

end Colour
end
