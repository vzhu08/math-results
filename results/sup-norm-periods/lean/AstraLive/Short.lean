import AstraLive.Extend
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

theorem short_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) (M f : G → ℝ)
    (keep : ∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b)
    (lower : ∀ a b, f (b+a) - f b ≤ M a)
    (fixed : ∀ a, a ≠ 0 → (∃ b, b ≠ 0 ∧ L (a+b) = L a + L b) → f a = L a)
    (drop : ∀ t, t ≠ 0 → (∀ b, b ≠ 0 → L (t+b) < L t + L b) → M t < L t)
    (a b c : G) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    L (a+b+c) < L a + L b + L c := by
  by_contra h
  have habc : L (a+b+c) = L a + L b + L c := by
    linarith [sub a b, sub (a+b) c]
  have hnabc : a+b+c ≠ 0 := by
    intro he
    rw [he, h0] at habc
    linarith [hp a ha, hp b hb, hp c hc]
  obtain ⟨r, ht, hext, hterm⟩ := terminal_full L h0 hp sub (a+b+c) hnabc
  have hr : 0 ≤ L r := by
    by_cases he : r = 0
    · rw [he, h0]
    · exact (hp r he).le
  have hcr : L (c+r) = L c + L r := by
    have hs := sub (a+b) (c+r)
    rw [← add_assoc (a+b) c r] at hs
    linarith [sub a b, sub c r]
  have hncr : c+r ≠ 0 := by
    intro he
    rw [he, h0] at hcr
    linarith [hp c hc]
  have hfull : L (a+b+(c+r)) = L a + L b + L (c+r) := by
    rw [← add_assoc (a+b) c r, hext, habc, hcr]
    ring
  have step : ∀ u v w : G, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      L (v+u+w) = L v + L u + L w → L u ≤ M u := by
    intro u v w hu hv hw he
    have hvu := (extend_full L M sub keep v u w he).1
    have hnvu : v+u ≠ 0 := by
      intro hz
      rw [hz, h0] at hvu
      linarith [hp v hv, hp u hu]
    have hvuw : L (v+u+w) = L (v+u) + L w := by
      rw [hvu, he]
    have hfv := fixed v hv ⟨u, hu, hvu⟩
    have hfvu := fixed (v+u) hnvu ⟨w, hw, hvuw⟩
    have hl := lower u v
    rw [hfvu, hfv, hvu] at hl
    linarith
  have hma : L a ≤ M a := by
    apply step a b (c+r) ha hb hncr
    rw [add_comm b a, add_comm (L b) (L a), hfull]
  have hmb : L b ≤ M b := step b a (c+r) hb ha hncr hfull
  have hmcr : L (c+r) ≤ M (c+r) := by
    apply step (c+r) a b hncr ha hb
    rw [add_right_comm a (c+r) b, add_right_comm (L a) (L (c+r)) (L b), hfull]
  have hm := (extend_full L M sub keep a b (c+r) hfull).2.2.2
  have hd := drop (a+b+c+r) ht hterm
  rw [add_assoc (a+b) c r, hm, hfull] at hd
  linarith

end SupPeriods
