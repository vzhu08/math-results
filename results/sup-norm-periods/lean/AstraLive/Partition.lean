import AstraLive.Bipart
import AstraLive.Realize
import AstraLive.Second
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

theorem partition_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) (L : G → ℝ) (length : ∀ a, L a = dist (x a) (x 0)) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) (ne : P.Nonempty)
    (short : ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c)
    (inside : ∀ (δ η : ℝ) (f : G → ℝ), 0 < δ → 5*δ < η → f 0 < ρ →
      (∀ v, f v = if v ∈ P then L v - δ else L v + δ) →
      (∀ a d i, 0 < L d - (x (a+d) i - x a i) → η ≤ L d - (x (a+d) i - x a i)) →
      (∀ u v, L (u-v) ≤ f u + f v) → (∀ u, ∃ v, L (u-v) = f u + f v) →
      let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
      ∀ d ∈ P, M d = L d - 2*δ) :
    (∀ a, a ∈ P ↔ -a ∈ P) ∧
    ∀ a b, a ≠ 0 → b ≠ 0 → L (a-b) = L a + L b → (a ∈ P ↔ b ∉ P) := by
  have hL : L = fun a => dist (x a) (x 0) := funext length
  subst L
  let L := fun a : G => dist (x a) (x 0)
  obtain ⟨h0, hp, hsymm, hdist, hsub, _⟩ := metric_full x hx ht
  obtain ⟨η, hη, _, hgapx, hgap, _⟩ := gaps_full x L
  let δ := min (η / 6) (ρ / 2)
  have hd : 0 < δ := by
    unfold δ
    exact lt_min (by positivity) (by positivity)
  have hdη : δ ≤ η / 6 := min_le_left _ _
  have hdρ : δ ≤ ρ / 2 := min_le_right _ _
  have he : 5 * δ < η := by
    linarith only [hdη, hη]
  let f : G → ℝ := fun v => if v ∈ P then L v - δ else L v + δ
  have hdef : ∀ v, f v = if v ∈ P then L v - δ else L v + δ :=
    fun _ => rfl
  obtain ⟨hf0, htight, hpairs⟩ :=
    second_full L h0 hp hsymm hsub P hz ind maximal δ hd f hdef ne η he hgap
  have hsmall : f 0 < ρ := by
    rw [hf0]
    linarith only [hdρ, hr]
  refine bipart_full L h0 hp hsymm hsub P hz ind maximal δ hd f hdef short ?_
  constructor
  · refine realize_full x hx ht ρ stable f hsmall ?_ ?_
    · intro u v
      rw [hdist u v]
      exact htight u v
    · intro u
      obtain ⟨v, hv⟩ := hpairs u
      exact ⟨v, (hdist u v).trans hv⟩
  · exact inside δ η f hd he hsmall hdef hgapx htight hpairs

end SupPeriods
