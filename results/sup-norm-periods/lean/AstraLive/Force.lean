import AstraLive.Drop
import AstraLive.Centres
import AstraLive.Lower
import AstraLive.Short
import AstraLive.Tight
import AstraLive.Signslope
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

theorem force_full {G : Type} [AddCommGroup G] [Fintype G] (L : G → ℝ) (h0 : L 0 = 0) (hp : ∀ d, d ≠ 0 → 0 < L d)
    (symm : ∀ d, L (-d) = L d) (sub : ∀ d e, L (d+e) ≤ L d + L e) [Nontrivial G] (δ η : ℝ) (hd : 0 < δ) (he : 5*δ < η)
    (lg : ∀ d, 0 < L d → η ≤ L d)
    (pg : ∀ u v, 0 < L u + L v - L (u-v) → η ≤ L u + L v - L (u-v))
    (mg : ∀ d v, 0 < L d - |L (v+d) - L v| → η ≤ L d - |L (v+d) - L v|)
    (realize : ∀ f : G → ℝ, f 0 = δ → (∀ u v, L (u-v) ≤ f u + f v) →
      (∀ u, ∃ v, L (u-v) = f u + f v) →
      let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
      ∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b) :
    ∀ a b c, a ≠ 0 → b ≠ 0 → c ≠ 0 → L (a+b+c) < L a + L b + L c := by
  classical
  let T : Set G := {u | u ≠ 0 ∧ ∀ r, r ≠ 0 → L (u+r) < L u + L r}
  have hT : ∀ u, u ∈ T ↔ u ≠ 0 ∧ ∀ r, r ≠ 0 → L (u+r) < L u + L r :=
    fun _ => Iff.rfl
  let s := fun u : G => if u = 0 then (1 : ℝ) else if u ∈ T then -1 else 0
  have hsign := signslope_full L h0 hp symm sub T hT
  have hs : ∀ u, |s u| ≤ 1 := hsign.1
  have hsub : ∀ u v, L (u-v) ≤ L u + L v := by
    intro u v
    rw [sub_eq_add_neg, ← symm v]
    exact sub u (-v)
  have hgap : ∀ u v, L (u-v) < L u + L v → η ≤ L u + L v - L (u-v) := by
    intro u v h
    exact pg u v (sub_pos.mpr h)
  let f := fun u => L u + δ * s u
  have htight := tight_full L s δ η hd he hs hsub hgap hsign.2.1 hsign.2.2
  have fz : f 0 = δ := by
    simp [f, s, h0]
  let M := fun d => Finset.univ.sup' Finset.univ_nonempty (fun v => |f (v+d) - f v|)
  have keep : ∀ a b, L (a+b) = L a + L b → M (a+b) = M a + M b :=
    realize f fz htight.1 htight.2
  have lower : ∀ a b, f (b+a) - f b ≤ M a := (lower_full f).1
  have fixed : ∀ a, a ≠ 0 → (∃ b, b ≠ 0 ∧ L (a+b) = L a + L b) → f a = L a := by
    intro a ha hex
    obtain ⟨b, hb, hab⟩ := hex
    have hnt : a ∉ T := by
      intro hat
      exact (ne_of_lt (((hT a).mp hat).2 b hb)) hab
    simp [f, s, ha, hnt]
  have negT : ∀ t, t ∈ T → -t ∈ T := by
    intro t ht
    obtain ⟨ht0, ht'⟩ := (hT t).mp ht
    apply (hT (-t)).mpr
    refine ⟨neg_ne_zero.mpr ht0, ?_⟩
    intro r hr
    have h := ht' (-r) (neg_ne_zero.mpr hr)
    rw [symm r] at h
    rw [← symm (-t + r), neg_add_rev, neg_neg, add_comm (-r) t, symm t]
    exact h
  have fterm : ∀ t, t ∈ T → f t = L t - δ := by
    intro t ht
    have ht0 := ((hT t).mp ht).1
    simp [f, s, ht0, ht, sub_eq_add_neg]
  have close : ∀ v, |f v - L v| ≤ δ := by
    intro v
    change |L v + δ * s v - L v| ≤ δ
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hd]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hs v) hd.le
  refine short_full L h0 hp symm sub M f keep lower fixed ?_
  intro t ht terminal
  have htT : t ∈ T := (hT t).mpr ⟨ht, terminal⟩
  have ft : f t = L t - δ := fterm t htT
  have fn : f (-t) = L t - δ := by
    rw [fterm (-t) (negT t htT), symm t]
  have gap : ∀ v, v ≠ 0 → v ≠ -t → η ≤ L t - |L (v+t) - L v| := by
    intro v hv hvn
    apply mg t v
    apply sub_pos.mpr
    have hle : |L (v+t) - L v| ≤ L t := by
      have hrev := sub (v+t) (-t)
      rw [add_assoc, add_neg_cancel, add_zero, symm t] at hrev
      apply abs_le.mpr
      constructor <;> linarith only [hrev, sub v t]
    apply lt_of_le_of_ne hle
    intro heq
    exact ((centres_full L h0 hp symm sub t ht terminal v).mp heq).elim hv hvn
  have hdrop : M t = L t - 2 * δ :=
    drop_full L h0 hp symm sub f δ η hd he t (lg t (hp t ht)) fz ft fn close gap
  rw [hdrop]
  linarith only [hd]

end SupPeriods
