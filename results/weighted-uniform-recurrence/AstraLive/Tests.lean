import AstraLive.Coordinates
import AstraLive.Full

namespace URec.Elim

open Set Finset
open scoped Classical
noncomputable section

theorem finite_level (p D N : ℕ) (B g h : ℕ → ℕ) :
    Cases (vars D) (fun w x =>
      (∀ j : Fin (D+1), dist (crop D x j.val) 0 ≤ (B j.val:ℝ)) ∧
      level w p g h N (crop D x)) := by
  apply Cases.both
  · apply Cases.each
    intro j
    exact (Four.sample D _).upper Four.zero (p_nat _)
  unfold level
  apply Cases.both
  · apply ((Four.sample D 0).upper Four.unit Poly.zero).congr
    intro w x
    simp
  apply Cases.both
  · apply Cases.upTo
    intro q _
    apply Cases.upTo
    intro m _
    apply Cases.some
    intro i
    unfold hit
    apply Cases.each
    intro j
    exact ((Four.sample D _).weight _).upper (Four.sample D _) (p_eps _)
  apply Cases.upTo
  intro L _
  apply Cases.each
  intro i
  exact (Four.sample D _).lower Four.unit (p_eps _)

theorem level_signs (p : ℕ) (B g h : ℕ → ℕ) (N : ℕ) :
    Signs (fun w => ∃ z ∈ box B, level w p g h N z) := by
  apply (finite_level p (width g h N) N B g h).eliminate.congr
  intro w
  exact (window w p B g h N).symm

theorem removal_signs :
    ∃ test : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → W → Prop,
      (∀ p B g h N, Signs (test p B g h N)) ∧
      ∀ w, (∀ (X : Type) [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
        [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X],
        ∀ (T : X →L[ℂ] X) (x : X), WRec w T x → Recurs T x) ↔
        ¬ ∃ p B g h, ∀ N, test p B g h N w := by
  exact ⟨fun p B g h N w => ∃ z ∈ box B, level w p g h N z,level_signs,
    fun w => hausdorff_criterion w⟩

end
end URec.Elim
