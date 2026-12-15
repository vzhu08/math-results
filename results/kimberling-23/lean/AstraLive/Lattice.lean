import AstraLive.Statement
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace SpecialNumbers

/-- Integral sequences with a complex recurrence admit finite integer codes.
    Stabilize the lattice of initial blocks of shifted solutions. -/
theorem integral_code (u : ℕ → ℤ) (E : LinearRecurrence ℂ)
    (hu : E.IsSolution (fun n => (u n : ℂ))) : ∃ j, term j = u := by
  classical
  let v (a : ℕ) (k : Fin E.order) := u (k.val + a)
  let A (d : ℕ) := Submodule.span ℤ (Set.range (fun i : Fin d => v i.val))
  let chain : ℕ →o Submodule ℤ (Fin E.order → ℤ) :=
    ⟨A, by
      intro m n h
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castLE h i, rfl⟩⟩
  obtain ⟨d, hd⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance chain
  have hv : v d ∈ A d := by
    change v d ∈ chain d
    rw [hd (d+1) (Nat.le_succ d)]
    exact Submodule.subset_span ⟨Fin.last d, rfl⟩
  unfold A at hv
  rw [Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  let w (a : ℕ) : E.solSpace :=
    ⟨fun n => (u (n + a) : ℂ), by
      intro n
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hu (n + a)⟩
  have hw : (∑ i : Fin d, (c i : ℂ) • w i.val) = w d := by
    apply E.toInit.injective
    rw [map_sum]
    funext k
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hk := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    have hk' := congrArg (fun z : ℤ => (z : ℂ)) hk
    simp only [Int.cast_sum, Int.cast_mul] at hk'
    exact hk'
  let F : LinearRecurrence ℤ := ⟨d, c⟩
  have hF : F.IsSolution u := by
    have hs := congrArg E.solSpace.subtype hw
    rw [map_sum] at hs
    intro n
    have hn := congrFun hs n
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hn
    have hcast : (u (n + d) : ℂ) =
        ((∑ i : Fin d, c i * u (n + i.val) : ℤ) : ℂ) := by
      simp only [Int.cast_sum, Int.cast_mul]
      exact hn.symm
    exact Int.cast_injective hcast
  let C : Data := ⟨d, c, fun i => u i⟩
  refine ⟨Encodable.encode C, ?_⟩
  have hC : unpack (Encodable.encode C) = C := by
    simp [unpack, Encodable.encodek]
  funext n
  unfold term
  rw [hC]
  exact (F.eq_mk_of_is_sol_of_eq_init (init := fun i => u i) hF (fun _ => rfl) n).symm

/-- Conversely an integer code producing a nonzero sequence works over ℂ. -/
theorem decode (j : ℕ) (hn : term j 0 ≠ 0) :
    ∃ E : LinearRecurrence ℂ, 0 < E.order ∧
      E.IsSolution (fun n => (term j n : ℂ)) := by
  let C := unpack j
  let F : LinearRecurrence ℤ := ⟨C.1, C.2.1⟩
  have h : F.IsSolution (term j) := F.is_sol_mkSol C.2.2
  have hd : 0 < F.order := by
    by_contra! hz
    have hz' := h 0
    simp [Nat.eq_zero_of_le_zero hz] at hz'
    exact hn hz'
  refine ⟨⟨F.order, fun i => (F.coeffs i : ℂ)⟩, hd, ?_⟩
  intro n
  dsimp only
  rw [h n, Int.cast_sum]
  simp only [Int.cast_mul]

end SpecialNumbers
