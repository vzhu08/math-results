import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open Complex
namespace CubicBernstein

noncomputable def p (a b z : ℂ) : ℂ := a * (1 + z)^3 + 4 * b * z * (1 + z)
noncomputable def dp (a b z : ℂ) : ℂ := 3 * a * (1 + z)^2 + 4 * b * (2 * z + 1)
noncomputable def sharpSq : ℝ := (59 + 11 * Real.sqrt 33) / 24

set_option maxHeartbeats 5000000 in
theorem sharp_cubic :
    (∀ (a b : ℂ) (M : ℝ), (∀ z : ℂ, normSq z = 1 → normSq (p a b z) ≤ M) →
      ∀ z : ℂ, normSq z = 1 → normSq (dp a b z) ≤ sharpSq * M) ∧
    (∃ b z : ℂ, normSq z = 1 ∧ 0 < normSq (p 1 b 1) ∧
      (∀ w : ℂ, normSq w = 1 → normSq (p 1 b w) ≤ normSq (p 1 b 1)) ∧
      normSq (dp 1 b z) = sharpSq * normSq (p 1 b 1)) := by
  let y := (Real.sqrt 33 - 3) / 8
  let m := 3 * (2 * y + 1) / 2
  let X := (4 * y + 3) / 6
  let Q := 17 * y / 4 + 21 / 8
  have hr : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hy : 8 * y ^ 2 + 6 * y = 3 := by
    dsimp [y]
    linear_combination hr / 8
  have hb : 1 / 3 < y ∧ y < 1 / 2 := by
    dsimp [y]
    constructor <;> nlinarith [Real.sqrt_nonneg 33]
  have yp : 0 < y := by linarith [hb.1]
  have yt : 0 < 1 - y := by linarith [hb.2]
  have mp : 0 < m := by unfold m; positivity
  have hs : sharpSq = (22 * y + 23) / 6 := by unfold sharpSq y; ring
  have hn : Q * (1 + m*y) = 4*m*y*(1-y)^2*sharpSq := by
    rw [hs]
    unfold Q m
    linear_combination (-11*y^3/2 + 53*y^2/8 + 51*y/16 - 7/8) * hy
  have hX : 4*X*y = 1 := by
    unfold X
    linear_combination hy / 3
  have h4 : normSq (4 : ℂ) = 16 := by norm_num [normSq_apply]
  have him (z : ℂ) (x : ℝ) (hz : normSq z = 1) (hx : z.re = 2*x-1) :
      z.im^2 = 4*x*(1-x) := by
    rw [normSq_apply, hx] at hz
    linear_combination hz
  have hplus (z : ℂ) (x : ℝ) (hz : normSq z = 1) (hx : z.re = 2*x-1) :
      (1 + z)^2 = 4 * (x : ℂ) * z := by
    apply Complex.ext <;> norm_num [pow_two, hx]
    · linear_combination -him z x hz hx
    · ring
  have hp (a b z : ℂ) (x : ℝ) (hz : normSq z = 1) (hx : z.re = 2*x-1) :
      normSq (p a b z) = 64*x*normSq ((x : ℂ)*a+b) := by
    have h1 : normSq (1 + z) = 4*x := by
      norm_num [normSq_apply, hx]
      linear_combination him z x hz hx
    have h2 : p a b z = 4*z*(1+z)*((x : ℂ)*a+b) := by
      unfold p
      rw [pow_succ, hplus z x hz hx]
      ring
    rw [h2, normSq_mul, normSq_mul, normSq_mul, h4, hz, h1]
    ring
  let d (x v : ℝ) : ℂ := ⟨1+2*x, -v⟩
  have hdp (a b z : ℂ) (x : ℝ) (hz : normSq z = 1) (hx : z.re = 2*x-1) :
      normSq (dp a b z) = 16 * normSq (3 * (x : ℂ) * a + d x z.im * b) := by
    have hd : 2*z+1 = z*d x z.im := by
      apply Complex.ext <;> norm_num [d, hx]
      · linear_combination -him z x hz hx
      · ring
    have he : dp a b z = 4*z*(3*(x : ℂ)*a+d x z.im*b) := by
      unfold dp
      rw [hplus z x hz hx, hd]
      ring
    rw [he, normSq_mul, normSq_mul, h4, hz, mul_one]
  have hcs (C D F G : ℂ) :
      m * normSq (C*F + D*G) ≤ (normSq C + m*normSq D) * (m*normSq F + normSq G) := by
    let R : ℂ := (⟨C.re, -C.im⟩ : ℂ)*G - (m : ℂ)*(⟨D.re, -D.im⟩ : ℂ)*F
    have he : m * normSq (C*F + D*G) + normSq R =
        (normSq C + m*normSq D) * (m*normSq F + normSq G) := by
      norm_num [R, normSq_apply]
      ring
    exact he ▸ (le_add_of_nonneg_right (normSq_nonneg R) :
      m * normSq (C*F + D*G) ≤ m * normSq (C*F + D*G) + normSq R)
  have hfactor (x v : ℝ) (hv : v^2 = 4*x*(1-x)) :
      normSq (3*(x : ℂ) - (y : ℂ)*d x v) +
        m*normSq (d x v - 3*(x : ℂ)) ≤ Q := by
    have he : normSq (3*(x : ℂ) - (y : ℂ)*d x v) +
        m*normSq (d x v - 3*(x : ℂ)) =
        Q - (3/2)*(14*y-3)*(x-X)^2 := by
      norm_num [d, normSq_apply, m, Q, X]
      linear_combination (y^2 + 3*y + 3/2) * hv + (-5*x/2 + 7*y/6 + 3/4) * hy
    rw [he]
    have hcurv : 0 < 14*y-3 := by linarith [hb.1]
    exact sub_le_self _ (by positivity)
  have hcontact (a b : ℂ) :
      normSq (p a b 1) = 64*normSq (a+b) := by
    simpa using hp a b 1 1 (by simp) (by norm_num)
  have hup (a b : ℂ) (M : ℝ)
      (hm : ∀ z : ℂ, normSq z = 1 → normSq (p a b z) ≤ M) :
      64*y*(m*normSq (a+b) + normSq ((y : ℂ)*a+b)) ≤ (1+m*y)*M := by
    let t := Real.sqrt (y*(1-y))
    let w : ℂ := ⟨2*y-1, 2*t⟩
    have ht : t^2 = y*(1-y) := Real.sq_sqrt (by positivity)
    have hw : normSq w = 1 := by
      simp only [normSq_apply, w]
      linear_combination 4 * ht
    have hG := hm w hw
    rw [hp a b w y hw rfl] at hG
    have hF := hm 1 (by simp)
    rw [hcontact] at hF
    linear_combination (m*y) * hF + hG
  constructor
  · intro a b M hm z hz
    let x := (z.re + 1) / 2
    have hx : z.re = 2*x-1 := by unfold x; ring
    let C := 3*(x : ℂ) - (y : ℂ)*d x z.im
    let D := d x z.im - 3*(x : ℂ)
    let F := a+b
    let G := (y : ℂ)*a+b
    let L := 3*(x : ℂ)*a+d x z.im*b
    have hi : C*F + D*G = ((1-y : ℝ) : ℂ)*L := by
      rw [ofReal_sub, ofReal_one]
      unfold C D F G L
      ring
    have hleft := hcs C D F G
    rw [hi, normSq_mul, normSq_ofReal] at hleft
    have hU : 0 ≤ m*normSq F + normSq G :=
      add_nonneg (mul_nonneg mp.le (normSq_nonneg F)) (normSq_nonneg G)
    have h1 := hleft.trans
      (mul_le_mul_of_nonneg_right (hfactor x z.im (him z x hz hx)) hU)
    have hQ : 0 ≤ Q := by unfold Q; positivity
    apply le_of_mul_le_mul_left _ (show 0 < 4*m*y*(1-y)^2 by positivity)
    rw [hdp a b z x hz hx]
    calc
      4*m*y*(1-y)^2 * (16*normSq L) =
        64*y*(m*((1-y)*(1-y)*normSq L)) := by ring
      _ ≤ 64*y*(Q*(m*normSq F + normSq G)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Q*(64*y*(m*normSq F + normSq G)) := by ring
      _ ≤ Q*((1+m*y)*M) := mul_le_mul_of_nonneg_left (hup a b M hm) hQ
      _ = 4*m*y*(1-y)^2 * (sharpSq*M) := by
        rw [← mul_assoc Q, hn]
        ring
  · let u := Real.sqrt (y - 1/4)
    let b : ℂ := ⟨-y-1/2, u⟩
    let z : ℂ := ⟨2*X-1, 4*X*u⟩
    have hu : u^2 = y-1/4 := Real.sq_sqrt (by linarith [hb.1])
    have hz : normSq z = 1 := by
      simp only [normSq_apply, z]
      linear_combination (16*X^2)*hu + (4*X)*hX
    have hM : normSq (p 1 b 1) = 64*y^2 := by
      rw [hcontact]
      norm_num [b, normSq_apply]
      linear_combination hu
    refine ⟨b, z, hz, ?_, ?_, ?_⟩
    · rw [hM]
      positivity
    · intro w hw
      let x := (w.re + 1) / 2
      have hx : w.re = 2*x-1 := by unfold x; ring
      have hle : 0 ≤ 1-x := by
        nlinarith only [him w x hw hx, sq_nonneg w.im, sq_nonneg (x-1)]
      have he : 64*x*normSq ((x : ℂ)*1+b) = 64*y^2 - 64*(1-x)*(x-y)^2 := by
        norm_num [b, normSq_apply]
        linear_combination (64*x)*hu
      rw [hp 1 b w x hw hx, hM, he]
      exact sub_le_self _ (by positivity)
    · have hL : 3*(X : ℂ)*1+d X z.im*b = (⟨X-y, (2+4*X)*u⟩ : ℂ) := by
        apply Complex.ext <;> norm_num [b, d, z]
        · linear_combination (4*X)*hu + hX/2
        · linear_combination u*hX
      have hv : normSq (⟨X-y, (2+4*X)*u⟩ : ℂ) = 4*sharpSq*y^2 := by
        simp only [hs, normSq_apply]
        unfold X
        linear_combination (64*y^2/9 + 64*y/3 + 16)*hu + (5/4 - 17*y/18)*hy
      rw [hdp 1 b z X hz rfl, hM, hL, hv]
      ring

noncomputable def pal (a c z : ℂ) : ℂ := a + c * z + c * z^2 + a * z^3

noncomputable def circleMax (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = 1})

theorem ratio_of_coordinate_norms :
    IsGreatest {r : ℝ | ∃ a c : ℂ, a ≠ 0 ∧
      r = circleMax (deriv (pal a c)) / circleMax (pal a c)}
      (Real.sqrt sharpSq) := by
  have hpal (a b : ℂ) : pal a (3*a + 4*b) = p a b := by
    funext z
    unfold pal p
    ring
  have hd (a b : ℂ) : deriv (p a b) = dp a b := by
    funext z
    have hi := hasDerivAt_id z
    have hj := hi.const_add (1 : ℂ)
    have hk := ((hj.fun_pow 3).const_mul a).add ((hi.const_mul (4*b)).mul hj)
    have hd' : deriv (p a b) z =
        a * (↑(3:ℕ) * (1 + z)^(3-1) * 1) + (4*b*1*(1+z) + 4*b*z*1) := hk.deriv
    rw [hd']
    norm_num [dp]
    ring
  have hc : IsCompact {z : ℂ | ‖z‖ = 1} := by
    have he : {z : ℂ | ‖z‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
      ext z
      simp [Metric.mem_sphere]
    rw [he]
    exact isCompact_sphere _ _
  have hmax (f : ℂ → ℂ) (hf : Continuous f) :
      ∃ z : ℂ, normSq z = 1 ∧ circleMax f = ‖f z‖ ∧
        ∀ w : ℂ, normSq w = 1 → normSq (f w) ≤ (circleMax f)^2 := by
    obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn ⟨1, by simp⟩ hf.norm.continuousOn
    have he : circleMax f = ‖f z‖ := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact hm hw
    change ‖z‖ = 1 at hz
    refine ⟨z, by rw [normSq_eq_norm_sq, hz, one_pow], he, ?_⟩
    intro w hw
    rw [normSq_eq_norm_sq] at hw
    have hw' : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    rw [he, normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (show ‖f w‖ ≤ ‖f z‖ from hm hw') 2
  have hs : 0 ≤ sharpSq := by unfold sharpSq; positivity
  have cp (a b : ℂ) : Continuous (p a b) := by
    unfold p
    fun_prop
  have cd (a b : ℂ) : Continuous (dp a b) := by
    unfold dp
    fun_prop
  have hup (a b : ℂ) : circleMax (dp a b) / circleMax (p a b) ≤ Real.sqrt sharpSq := by
    obtain ⟨x, _, hx, hm⟩ := hmax _ (cp a b)
    obtain ⟨z, hz, he, _⟩ := hmax _ (cd a b)
    have hu := sharp_cubic.1 a b _ hm z hz
    rw [normSq_eq_norm_sq, hx] at hu
    rw [hx, he]
    rcases (norm_nonneg (p a b x)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      exact Real.sqrt_nonneg _
    apply (div_le_iff₀ h0).2
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) h0.le)).mp
    rw [mul_pow, Real.sq_sqrt hs]
    exact hu
  constructor
  · obtain ⟨b, z, hz, hp, hm, he⟩ := sharp_cubic.2
    refine ⟨1, 3*1 + 4*b, one_ne_zero, ?_⟩
    rw [hpal, hd]
    apply le_antisymm _ (hup 1 b)
    obtain ⟨x, hx, hX, hx'⟩ := hmax _ (cp 1 b)
    obtain ⟨w, _, hW, hw'⟩ := hmax _ (cd 1 b)
    have hM : (circleMax (p 1 b))^2 = normSq (p 1 b 1) := by
      apply le_antisymm _ (hx' 1 (by simp))
      rw [hX, ← normSq_eq_norm_sq]
      exact hm x hx
    have hpos : 0 < circleMax (p 1 b) := by
      rw [← hM, hX] at hp
      rw [hX]
      exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hp; norm_num at hp)
    apply (le_div_iff₀ hpos).2
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hpos.le)
      (show 0 ≤ circleMax (dp 1 b) by rw [hW]; exact norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hs, hM, ← he]
    exact hw' z hz
  · rintro r ⟨a, c, _, rfl⟩
    have he : pal a c = p a ((c - 3*a)/4) := by
      rw [← hpal]
      congr 1
      ring
    rw [he, hd]
    exact hup _ _

end CubicBernstein

theorem CubicBernstein.greatest_ratio :
    let pal : ℂ → ℂ → ℂ → ℂ := fun a c z => a + c * z + c * z^2 + a * z^3
    let circleMax : (ℂ → ℂ) → ℝ := fun f =>
      sSup ((fun z => ‖f z‖) '' {z : ℂ | ‖z‖ = 1})
    let sharpSq : ℝ := (59 + 11 * Real.sqrt 33) / 24
    IsGreatest {r : ℝ | ∃ a c : ℂ, a ≠ 0 ∧
      r = circleMax (deriv (pal a c)) / circleMax (pal a c)}
      (Real.sqrt sharpSq) := by
  exact CubicBernstein.ratio_of_coordinate_norms
