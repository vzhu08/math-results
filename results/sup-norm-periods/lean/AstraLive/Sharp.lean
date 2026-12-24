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

theorem sharp_full (n : ℕ) :
    ∃ T : (Fin n → ℝ) → Fin n → ℝ, (∀ x y, dist (T x) (T y) ≤ dist x y) ∧
      ∃ x, Function.minimalPeriod T x = 2 ^ n := by
  let m := 2 ^ n
  have hm : 0 < m := by
    unfold m
    positivity
  letI : NeZero m := ⟨hm.ne'⟩
  let e : ZMod m ≃ (Fin n → Fin 2) :=
    Fintype.equivOfCardEq (by
      rw [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
  let v : ZMod m → Fin n → ℝ := fun a i => ((e a i).val : ℝ)
  have hv : Function.Injective v := by
    intro a b h
    apply e.injective
    funext i
    apply Fin.ext
    have hi := congrFun h i
    change ((e a i).val : ℝ) = ((e b i).val : ℝ) at hi
    exact_mod_cast hi
  have hcoord (a : ZMod m) (i : Fin n) : v a i = 0 ∨ v a i = 1 := by
    change ((e a i).val : ℝ) = 0 ∨ ((e a i).val : ℝ) = 1
    generalize e a i = z
    fin_cases z <;> norm_num
  have hsep (a b : ZMod m) (hab : a ≠ b) : 1 ≤ dist (v a) (v b) := by
    have hne : ¬ ∀ i, v a i = v b i := by
      intro h
      exact hab (hv (funext h))
    obtain ⟨i, hi⟩ := not_forall.mp hne
    have hd := dist_le_pi_dist (v a) (v b) i
    have he : dist (v a i) (v b i) = 1 := by
      rcases hcoord a i with ha | ha <;>
        rcases hcoord b i with hb | hb <;>
        simp_all only [ha, hb, ne_eq, not_true_eq_false, Real.dist_eq] <;>
        norm_num
    exact he ▸ hd
  let f : (Fin n → ℝ) → Fin n → ZMod m → ℝ :=
    fun x i a => v (a + 1) i + dist x (v a)
  have hmin (x : Fin n → ℝ) (i : Fin n) :
      ∃ a : ZMod m, ∀ b, f x i a ≤ f x i b := by
    obtain ⟨a, _, ha⟩ :=
      Finset.exists_min_image Finset.univ (f x i) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  let p := fun (x : Fin n → ℝ) (i : Fin n) => Classical.choose (hmin x i)
  have hp (x : Fin n → ℝ) (i : Fin n) (b : ZMod m) :
      f x i (p x i) ≤ f x i b :=
    Classical.choose_spec (hmin x i) b
  let T : (Fin n → ℝ) → Fin n → ℝ := fun x i => f x i (p x i)
  have hle (x y : Fin n → ℝ) (i : Fin n) :
      T x i ≤ T y i + dist x y := by
    change f x i (p x i) ≤ f y i (p y i) + dist x y
    apply le_trans (hp x i (p y i))
    unfold f
    linarith [dist_triangle x y (v (p y i))]
  have hT (x y : Fin n → ℝ) : dist (T x) (T y) ≤ dist x y := by
    apply (dist_pi_le_iff dist_nonneg).2
    intro i
    rw [Real.dist_eq, abs_le]
    have h₁ := hle x y i
    have h₂ := hle y x i
    rw [dist_comm y x] at h₂
    constructor <;> linarith
  have hTv (a : ZMod m) : T (v a) = v (a + 1) := by
    funext i
    change f (v a) i (p (v a) i) = v (a + 1) i
    apply le_antisymm
    · apply le_trans (hp (v a) i a)
      simp [f]
    · generalize p (v a) i = b
      change v (a + 1) i ≤ v (b + 1) i + dist (v a) (v b)
      by_cases hab : a = b
      · subst b
        simp
      · have hd := hsep a b hab
        rcases hcoord (a + 1) i with ha | ha <;>
          rcases hcoord (b + 1) i with hb | hb <;> linarith
  have hit (k : ℕ) : T^[k] (v 0) = v (k : ZMod m) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hTv, Nat.cast_succ]
  refine ⟨T, hT, v 0, ?_⟩
  have hper : Function.IsPeriodicPt T m (v 0) := by
    change T^[m] (v 0) = v 0
    rw [hit, ZMod.natCast_self]
  have hdvd : Function.minimalPeriod T (v 0) ∣ m :=
    hper.minimalPeriod_dvd
  have hback : m ∣ Function.minimalPeriod T (v 0) := by
    have h := Function.isPeriodicPt_minimalPeriod T (v 0)
    change T^[Function.minimalPeriod T (v 0)] (v 0) = v 0 at h
    rw [hit] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp (hv h)
  exact Nat.dvd_antisymm hdvd hback

end SupPeriods
