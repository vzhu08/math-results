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

theorem maximal_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (A : Set G) (hn : (0:G) ∉ A)
    (hi : ∀ a ∈ A, ∀ b ∈ A, L (a-b) < L a + L b) :
    ∃ P : Set G, A ⊆ P ∧ (0:G) ∉ P ∧
      (∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b) ∧
      ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b := by
  classical
  let good : Set G → Prop := fun P =>
    A ⊆ P ∧ (0 : G) ∉ P ∧
      ∀ a ∈ P, ∀ b ∈ P, L (a - b) < L a + L b
  let U : Finset (Finset G) := (Finset.univ : Finset G).powerset
  let S : Finset (Finset G) := U.filter (fun P => good (P : Set G))
  have memS (P : Finset G) : P ∈ S ↔ good (P : Set G) := by
    have hu : P ∈ U := Finset.mem_powerset.mpr (Finset.subset_univ P)
    simp only [S, Finset.mem_filter, hu, true_and]
  have hS : S.Nonempty := by
    refine ⟨A.toFinset, (memS A.toFinset).mpr ?_⟩
    rw [Set.coe_toFinset]
    exact ⟨fun _ h => h, hn, hi⟩
  obtain ⟨P, hP, hmax⟩ := S.exists_max_image Finset.card hS
  have hgood : good (P : Set G) := (memS P).mp hP
  obtain ⟨hAP, hz, hind⟩ := hgood
  refine ⟨(P : Set G), hAP, hz, hind, ?_⟩
  intro a ha hnot
  by_contra hnbr
  have hlt : ∀ b ∈ (P : Set G), L (a - b) < L a + L b := by
    intro b hb
    apply lt_of_le_of_ne
    · simpa only [sub_eq_add_neg, symm b] using sub a (-b)
    · intro he
      exact hnbr ⟨b, hb, he⟩
  have hins : good (insert a (P : Set G)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact Set.mem_insert_iff.mpr (Or.inr (hAP hx))
    · intro h
      rcases Set.mem_insert_iff.mp h with h | h
      · exact ha h.symm
      · exact hz h
    · intro x hx y hy
      rcases Set.mem_insert_iff.mp hx with hxa | hx
      · subst x
        rcases Set.mem_insert_iff.mp hy with hya | hy
        · subst y
          rw [sub_self, h0]
          exact add_pos (hp a ha) (hp a ha)
        · exact hlt y hy
      · rcases Set.mem_insert_iff.mp hy with hya | hy
        · subst y
          rw [← symm (x - a), neg_sub, add_comm (L x) (L a)]
          exact hlt x hx
        · exact hind x hx y hy
  have hm : insert a P ∈ S := by
    apply (memS (insert a P)).mpr
    rw [Finset.coe_insert]
    exact hins
  have hle : (insert a P).card ≤ P.card := hmax (insert a P) hm
  have hnot' : a ∉ P := hnot
  rw [Finset.card_insert_of_notMem hnot'] at hle
  exact Nat.not_succ_le_self _ hle

end SupPeriods
