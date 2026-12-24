import AstraLive.Terminal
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

theorem signslope_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) [Nontrivial G] [DecidableEq G] (T : Set G) [DecidablePred (fun u => u ∈ T)]
    (terminal : ∀ u, u ∈ T ↔ u ≠ 0 ∧ ∀ r, r ≠ 0 → L (u+r) < L u + L r) :
    let s := fun u : G => if u = 0 then (1:ℝ) else if u ∈ T then -1 else 0
    (∀ u, |s u| ≤ 1) ∧ (∀ u v, L (u-v) = L u + L v → 0 ≤ s u + s v) ∧
      (∀ u, ∃ v, L (u-v) = L u + L v ∧ s u + s v = 0) := by
  intro s
  have hb : ∀ u, |s u| ≤ 1 := by
    intro u
    dsimp [s]
    split_ifs <;> norm_num
  have hz : s 0 = 1 := by
    simp [s]
  have hsingle : ∀ u v : G, u ≠ 0 → v ≠ 0 →
      L (u - v) = L u + L v → s u = 0 := by
    intro u v hu hv he
    have htu : u ∉ T := by
      intro ht
      have h := ((terminal u).mp ht).2 (-v) (neg_ne_zero.mpr hv)
      rw [← sub_eq_add_neg, symm v, he] at h
      exact (lt_irrefl _ h)
    simp [s, hu, htu]
  have hpair : ∀ u v : G, u ≠ 0 → v ≠ 0 →
      L (u - v) = L u + L v → s u + s v = 0 := by
    intro u v hu hv he
    have hrev : L (v - u) = L v + L u := by
      rw [← neg_sub u v, symm (u - v), he, add_comm]
    rw [hsingle u v hu hv he, hsingle v u hv hu hrev, add_zero]
  refine ⟨hb, ?_, ?_⟩
  · intro u v he
    by_cases hu : u = 0
    · rw [hu, hz]
      linarith [(abs_le.mp (hb v)).1]
    by_cases hv : v = 0
    · rw [hv, hz]
      linarith [(abs_le.mp (hb u)).1]
    exact (hpair u v hu hv he).ge
  · intro u
    by_cases hu : u = 0
    · obtain ⟨d, hd⟩ := exists_ne (0 : G)
      obtain ⟨r, hdr, _, ht⟩ := terminal_full L h0 hp sub d hd
      have hmem : d + r ∈ T := (terminal (d + r)).mpr ⟨hdr, ht⟩
      refine ⟨d + r, ?_, ?_⟩
      · rw [hu, zero_sub, symm (d + r), h0, zero_add]
      · simp [s, hu, hdr, hmem]
    by_cases ht : u ∈ T
    · refine ⟨0, ?_, ?_⟩
      · simp [h0]
      · simp [s, hu, ht]
    have hn : ¬ ∀ r, r ≠ 0 → L (u + r) < L u + L r := by
      intro h
      exact ht ((terminal u).mpr ⟨hu, h⟩)
    obtain ⟨r, hr⟩ := not_forall.mp hn
    have hr0 : r ≠ 0 := by
      intro he
      exact hr (fun hne => (hne he).elim)
    have he : L (u - -r) = L u + L (-r) := by
      rw [sub_neg_eq_add, symm r]
      exact le_antisymm (sub u r) (le_of_not_gt (fun hlt => hr (fun _ => hlt)))
    exact ⟨-r, he, hpair u (-r) hu (neg_ne_zero.mpr hr0) he⟩

end SupPeriods
