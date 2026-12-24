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

theorem honour_full {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (R : G → Fin n → G → Bool → Prop)
    (H : G → Fin n → G → Prop)
    (consistent : ∀ a i b c, H a i b → H a i c → R a i b true → R a i c false → False) :
    ∃ s : G → Fin n → Bool, ∀ a i b t, H a i b → R a i b t → s a i = t := by
  classical
  refine ⟨fun a i => if ∃ b, H a i b ∧ R a i b true then true else false, ?_⟩
  intro a i b t hb hr
  cases t with
  | false =>
    apply if_neg
    rintro ⟨c, hc, hrc⟩
    exact consistent a i c b hc hb hrc hr
  | true =>
    apply if_pos
    exact ⟨b, hb, hr⟩

end SupPeriods
