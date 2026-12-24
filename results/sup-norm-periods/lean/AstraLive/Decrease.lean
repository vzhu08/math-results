import AstraLive.Flipgap
import AstraLive.Rise
import AstraLive.Peak
import AstraLive.Readout
import AstraLive.Oriented
import AstraLive.Orient
import AstraLive.Partner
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

theorem decrease_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (x : G → Fin n → ℝ)
    (hx : Function.Injective x)
    (ht : ∀ a b t : G, dist (x (a+t)) (x (b+t)) = dist (x a) (x b)) (ρ : ℝ) (hr : 0 < ρ)
    (stable : ∀ y : G → Fin n → ℝ,
      (∀ a b t : G, dist (y (a+t)) (y (b+t)) = dist (y a) (y b)) →
      (∀ a, dist (y a) (x a) < ρ) → ∀ a b, a ≠ b → ∀ i,
      x a i - x b i = dist (x a) (x b) → y a i - y b i = dist (y a) (y b)) (L : G → ℝ) (length : ∀ a, L a = dist (x a) (x 0)) (P : Set G) [DecidablePred (fun v => v ∈ P)] (hz : (0:G) ∉ P)
    (ind : ∀ a ∈ P, ∀ b ∈ P, L (a-b) < L a + L b)
    (maximal : ∀ a, a ≠ 0 → a ∉ P → ∃ b ∈ P, L (a-b) = L a + L b) (δ : ℝ) (hd : 0 < δ) (f : G → ℝ)
    (defn : ∀ v, f v = if v ∈ P then L v - δ else L v + δ)  (η : ℝ) (he : 5*δ < η) (small : f 0 < ρ)
    (gap : ∀ a d i, 0 < L d - (x (a+d) i - x a i) → η ≤ L d - (x (a+d) i - x a i))
    (tight : ∀ u v, L (u-v) ≤ f u + f v)
    (pairs : ∀ u, ∃ v, L (u-v) = f u + f v)
    (d : G) (mem : d ∈ P) :
    let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
    M d = L d - 2*δ := by
  intro M
  have hL : L = fun a => dist (x a) (x 0) := funext length
  subst L
  let ℓ : G → ℝ := fun a => dist (x a) (x 0)
  obtain ⟨h0, hp, hsym, hdist, hsub, _⟩ := metric_full x hx ht
  have hn : d ≠ 0 := by
    intro h
    exact hz (h ▸ mem)
  obtain ⟨r, hadd, hend⟩ :=
    partner_full ℓ h0 hp hsym hsub P hz ind maximal d hn
  obtain ⟨i, s, hs, hw₀, hw₁⟩ :=
    orient_full x hx ht d r hn hadd
  obtain ⟨z, hzinj, hzi, hiso, hzstable⟩ :=
    oriented_full x hx ht ρ hr stable i s hs
  have hzt : ∀ a b t : G,
      dist (z (a+t)) (z (b+t)) = dist (z a) (z b) := by
    intro a b t
    rw [hiso, hiso, ht]
  have hzd (a b : G) : dist (z a) (z b) = ℓ (a-b) :=
    (hiso a b).trans (hdist a b)
  have hlip : ∀ a b : G, z a i - z b i ≤ ℓ (a-b) := by
    intro a b
    have hb : dist (z a i) (z b i) ≤ dist (z a) (z b) := by
      apply dist_le_pi_dist
    rw [Real.dist_eq, hzd] at hb
    exact (abs_le.mp hb).2
  have hw : z 0 i - z d i = ℓ d := by
    rw [hzi 0, hzi d]
    exact hw₀
  have hwr : z (-r) i - z d i = ℓ (d+r) := by
    rw [hzi (-r), hzi d]
    exact hw₁
  have hgap : ∀ v, 0 < ℓ v - (z v i - z 0 i) →
      η ≤ ℓ v - (z v i - z 0 i) := by
    intro v
    rw [hzi v, hzi 0]
    simpa only [zero_add] using flipgap_full x ℓ hsym η gap i s hs 0 v
  have hpeak := peak_full ℓ h0 hp hsym hsub P hz ind d mem
    (fun a => z a i) hlip hw δ η hd he hgap f defn
  have hrise := rise_full ℓ h0 hp hsym hsub P d r hend
    (fun a => z a i) hlip hwr δ hd f defn
  change M d = dist (x d) (x 0) - 2*δ
  rw [← hiso d 0]
  refine readout_full z hzinj hzt ρ hr hzstable d hn i ?_ f small
    ?_ ?_ δ hpeak hrise
  · rw [dist_comm (z 0) (z d), hiso]
    exact hw
  · intro u v
    rw [hzd]
    exact tight u v
  · intro u
    obtain ⟨v, hv⟩ := pairs u
    exact ⟨v, (hzd u v).trans hv⟩

end SupPeriods
