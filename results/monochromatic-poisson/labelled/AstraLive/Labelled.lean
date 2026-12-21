import AstraLive.Anchor
import AstraLive.Cost
import AstraLive.PalmBound
import AstraLive.Events

open Finset Real
namespace Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem labelled (E : I → Finset V) (c R : ℕ) (hc : 2 ≤ c)
    (hr : ∀ i, 2 ≤ (E i).card ∧ (E i).card ≤ R) :
    let q := rate c E
    let W := ∑ i, (q i)^2
    let D := ∑ v, degree E q v
    let V₂ := ∑ i, ∑ j, excess c E q i j
    ∀ A : Set (I → ℕ), |event (hits (c := c) E) A - poisson q A| ≤
      W + 3*V₂ + √2 * D * √((Nat.choose R 2 : ℝ) * (W + V₂ / (c-1:ℝ))) := by
  intro q W D V₂
  have : Nonempty (V → Fin c) := ⟨fun _ => ⟨0,by omega⟩⟩
  have hq (i : I) : 0 ≤ q i ∧ q i ≤ 1 := by
    have h : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    exact ⟨CostAux.rate_nn c E i,div_le_self zero_le_one (one_le_pow₀ h)⟩
  have he (i : I) : (E i).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide) (hr i).1)
  have hm (i : I) : ∃ u ∈ E i, ∀ v ∈ E i, degree E q v ≤ degree E q u :=
    exists_max_image (E i) (degree E q) (he i)
  choose a ha hmax using hm
  have hrows : (∑ i, ∑ j, discrepancy (hits (c := c) E) (paint E a) q i j) ≤
      3 * V₂ + 2 * ∑ i, q i * ∑ v ∈ (E i).erase (a i), degree E q v := by
    unfold V₂
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => recoloring_cost c hc E a ha i
  have hanc := anchor E c R hc (fun i => (hr i).2) q (fun i => (hq i).1) a ha hmax
  refine (all_events (hits (c := c) E) q (fun i => (hq i).1) _ ?_).2
  intro F hf
  have hp := palm_bound _ _ q (repaint c hc E a ha) hq univ F hf
  simp only [inter_univ] at hp
  rw [add_assoc W]
  exact hp.trans (add_le_add le_rfl (hrows.trans (add_le_add le_rfl hanc)))

end Colour
