import AstraLive.Realize
import AstraLive.Force
import AstraLive.Gaps
import AstraLive.Metric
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

theorem strict_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) :
    let L := fun a => dist (x a) (x 0)
    ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c := by
  intro L
  rcases subsingleton_or_nontrivial G with hG | hG
  · intro a b c ha hb hc
    exact (ha (Subsingleton.elim a 0)).elim
  obtain ⟨h0, hp, hsymm, hdist, hsub, _⟩ := metric_full x hx ht
  obtain ⟨η, hη, lg, _, pg, mg⟩ := gaps_full x L
  let δ := min (ρ / 2) (η / 6)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  have hρ : δ < ρ := by
    have h : δ ≤ ρ / 2 := min_le_left _ _
    linarith
  have he : 5 * δ < η := by
    have h : δ ≤ η / 6 := min_le_right _ _
    linarith
  refine force_full L h0 hp hsymm hsub δ η hd he lg pg mg ?_
  intro f fz tight pairs
  refine realize_full x hx ht ρ stable f ?_ ?_ ?_
  · rw [fz]
    exact hρ
  · intro u v
    rw [hdist u v]
    exact tight u v
  · intro u
    obtain ⟨v, hv⟩ := pairs u
    refine ⟨v, ?_⟩
    rw [hdist u v]
    exact hv

end SupPeriods
