import AstraLive.Defs

namespace URec.Annulus

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

def orbit (T : X →L[ℂ] X) (x : X) := Set.range (fun n : ℕ => T^[n] x)

def factors (T : X →L[ℂ] X) (x : X) := {s : ℂ | s • x ∈ closure (orbit T x)}

def visits (K : Set ℂ) (T : X →L[ℂ] X) (x : X) :=
  ∀ U ∈ 𝓝 x, Syndetic (fun n => ∃ a ∈ K, a • T^[n] x ∈ U)

def thick (E : Set ℕ) := ∀ d : ℕ,
  Syndetic (fun n => ∀ i : Fin (d+1), n + i.val ∈ E)

end URec.Annulus
