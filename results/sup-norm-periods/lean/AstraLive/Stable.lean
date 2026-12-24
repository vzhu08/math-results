import AstraLive.Rigid
import AstraLive.Minimal
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

namespace SupPeriods

theorem stable_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) :
    let W := fun y : G → Fin n → ℝ => {q : G × G × Fin n |
      q.1 ≠ q.2.1 ∧ y q.1 q.2.2 - y q.2.1 q.2.2 = dist (y q.1) (y q.2.1)}
    let R := fun y : G → Fin n → ℝ => Function.Injective y ∧
      ∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)
    ∃ z, R z ∧ W z ⊆ W x ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ g, dist (y g) (z g) < δ) → R y ∧ W y = W z := by
  classical
  intro W R
  obtain ⟨z, hz, hzx, hmin⟩ := minimal_full x hx ht
  obtain ⟨ε, hε, hrigid⟩ := rigidity_full z hz.1 hz.2
  let S := (Finset.univ : Finset (G × G)).filter fun p => p.1 ≠ p.2
  let gap := fun p : G × G => dist (z p.1) (z p.2) / 3
  let T : Finset ℝ := insert ε (S.image gap)
  have hεT : ε ∈ T := Finset.mem_insert_self _ _
  have hT : T.Nonempty := ⟨ε, hεT⟩
  let δ := T.min' hT
  have hδ : 0 < δ := by
    have hm : δ ∈ T := T.min'_mem hT
    rcases Finset.mem_insert.mp hm with he | hm
    · rw [he]
      exact hε
    · obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hm
      have hne : z p.1 ≠ z p.2 := by
        intro e
        exact (Finset.mem_filter.mp hp).2 (hz.1 e)
      rw [← he]
      exact div_pos (dist_pos.mpr hne) (by norm_num)
  have hδε : δ ≤ ε := T.min'_le ε hεT
  refine ⟨z, hz, hzx, δ, hδ, ?_⟩
  intro y hyt hy
  have hinj : Function.Injective y := by
    intro a b hab
    by_contra hne
    have hp : (a, b) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hgap : gap (a, b) ∈ T :=
      Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem gap hp))
    have hsep : δ ≤ dist (z a) (z b) / 3 :=
      T.min'_le (gap (a, b)) hgap
    have htri := dist_triangle (z a) (y a) (z b)
    rw [dist_comm (z a) (y a), hab] at htri
    have ha := hy a
    rw [hab] at ha
    linarith [hy b]
  have hRy : R y := ⟨hinj, hyt⟩
  have hsub : W y ⊆ W z :=
    hrigid y (fun g => lt_of_lt_of_le (hy g) hδε)
  exact ⟨hRy, hmin y hRy hsub⟩

end SupPeriods
