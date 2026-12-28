import AstraLive.GrowthFocus
import AstraLive.GrowthArc
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open Set Polynomial
namespace NonnegativeControl
namespace Residual

private def primitive (c d a b t : ℝ) :=
  (c*t + (Real.exp (-d*(b-t)) - Real.exp (-d*(t-a)))/d)/8

private theorem prim_deriv (c d a b : ℝ) (hd : 0 < d) (t : ℝ) :
    HasDerivAt (primitive c d a b) ((c + tailWeight d a b t)/8) t := by
  have hi := hasDerivAt_id' t
  have h₁ := ((hi.const_sub b).const_mul (-d)).exp
  have h₂ := ((hi.sub_const a).const_mul (-d)).exp
  unfold primitive tailWeight
  convert ((hi.const_mul c).add ((h₁.sub h₂).div_const d)).div_const 8 using 1
  field_simp
  ring

private theorem variation {v v' : ℝ → ℂ} {a b c d : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hb : ∀ t ∈ Icc a b, ‖v' t‖ ≤ (c + tailWeight d a b t)/8)
    (M : ℕ) (x : ℕ → ℝ) (hx : Monotone x) (hs : ∀ i, i ≤ M → x i ∈ Icc a b) :
    8 * ∑ i ∈ Finset.range M, ‖v (x (i+1)) - v (x i)‖ ≤ c*(b-a) + 2/d := by
  let B := primitive c d a b
  have hstep (r s : ℝ) (hr : r ∈ Icc a b) (ht : s ∈ Icc a b) (hrs : r ≤ s) :
      ‖v s - v r‖ ≤ B s - B r := by
    have hh (t) (h : t ∈ Icc r s) : t ∈ Icc a b := Icc_subset_Icc hr.1 ht.2 h
    have hD (t) (h : t ∈ Icc r s) : HasDerivAt (fun u => v u - v r) (v' t) t :=
      (hv t (hh t h)).sub_const _
    have hB (t) : HasDerivAt (fun u => B u - B r) ((c + tailWeight d a b t)/8) t :=
      (prim_deriv c d a b hd t).sub_const _
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t h => (hD t h).continuousAt.continuousWithinAt)
      (fun t h => (hD t (Ico_subset_Icc_self h)).hasDerivWithinAt)
      (by simp) hB (fun t h => hb t (hh t (Ico_subset_Icc_self h))) (right_mem_Icc.mpr hrs)
  have hsum : (∑ i ∈ Finset.range M, ‖v (x (i+1)) - v (x i)‖) ≤
      ∑ i ∈ Finset.range M, (B (x (i+1)) - B (x i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact hstep _ _ (hs _ hi'.le) (hs _ hi') (hx (Nat.le_succ _))
  rw [Finset.sum_range_sub (fun i => B (x i))] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  have h₀ := hs 0 (Nat.zero_le _)
  have hM := hs M le_rfl
  have hlin := mul_le_mul_of_nonneg_left (sub_le_sub hM.2 h₀.1) hc
  have he (r : ℝ) (hr : 0 ≤ r) : Real.exp (-d*r) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) hr)
  have h₁ := div_le_div_of_nonneg_right
    ((sub_le_self _ (Real.exp_pos (-d*(x M-a))).le).trans
      (he (b-x M) (sub_nonneg.mpr hM.2))) hd.le
  have h₂ := div_le_div_of_nonneg_right
    ((sub_le_self _ (Real.exp_pos (-d*(b-x 0))).le).trans
      (he (x 0-a) (sub_nonneg.mpr h₀.1))) hd.le
  unfold B primitive
  linear_combination hlin + h₁ + h₂

private def term (Q : ℂ → ℂ[X]) (u z : ℂ) (t : ℝ) :=
  Complex.exp ((z-u)*t) * (Q z).eval (t:ℂ) / (Q u).eval (t:ℂ)

private def termD (Q : ℂ → ℂ[X]) (u z : ℂ) (t : ℝ) :=
  (z-u) * term Q u z t +
    Complex.exp ((z-u)*t) * (Q z).derivative.eval (t:ℂ) / (Q u).eval (t:ℂ) -
    term Q u z t * ((Q u).derivative.eval (t:ℂ) / (Q u).eval (t:ℂ))

private theorem term_deriv (Q : ℂ → ℂ[X]) (u z : ℂ) (t : ℝ) (hu : (Q u).eval (t:ℂ) ≠ 0) :
    HasDerivAt (term Q u z) (termD Q u z t) t := by
  have he := (((hasDerivAt_id' (t:ℂ)).const_mul (z-u)).cexp).comp_ofReal
  have hz := ((Q z).hasDerivAt (t:ℂ)).comp_ofReal
  have hd := ((Q u).hasDerivAt (t:ℂ)).comp_ofReal
  unfold termD term
  convert (he.mul hz).div hd hu using 1
  simp only [Pi.mul_apply]
  field_simp

private theorem ratio_bound {P : ℂ → ℂ[X]} {u z V U : ℂ} {t K E : ℝ}
    (hk : 0 < K) (hE : 0 ≤ E) (hs : weightAt P z t ≤ E * weightAt P u t)
    (hV : ‖V‖ ≤ K * ‖(P z).eval (t:ℂ)‖) (hU : ‖(P u).eval (t:ℂ)‖ ≤ K * ‖U‖)
    (hne : U ≠ 0) : ‖Complex.exp ((z-u)*t) * V / U‖ ≤ K^2 * E := by
  rw [norm_div, norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.sub_re,
    sub_mul, Real.exp_sub, div_mul_eq_mul_div, div_div]
  have h₁ := mul_le_mul_of_nonneg_left hV (Real.exp_pos (z.re*t)).le
  have h₂ := mul_le_mul_of_nonneg_left hU (Real.exp_pos (u.re*t)).le
  unfold weightAt at hs
  have h₃ := mul_le_mul_of_nonneg_left hs hk.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hk.le hE)
  have hu := norm_pos_iff.mpr hne
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

private def scale (S : Finset ℂ) (K : ℝ) :=
  (2 * ∑ z ∈ S, ‖z‖) * K^2 + K^2 + K^2 * K^2

private theorem scale_nn (S : Finset ℂ) (K : ℝ) : 0 ≤ scale S K := by
  unfold scale
  positivity

private def Control (S : Finset ℂ) (P Q : ℂ → ℂ[X]) (u : ℂ) (K a b : ℝ) :=
  ∀ z ∈ S, ∀ x ∈ Icc a b, ‖(Q z).eval (x:ℂ)‖ ≤ K * ‖(P z).eval (x:ℂ)‖ ∧
    ‖(Q z).derivative.eval (x:ℂ)‖ ≤ K * ‖(P z).eval (x:ℂ)‖ ∧
    (z = u → ‖(P z).eval (x:ℂ)‖ ≤ K * ‖(Q z).eval (x:ℂ)‖)

variable {S : Finset ℂ} {P Q : ℂ → ℂ[X]} {u : ℂ} {W R η d a b K : ℝ}

private theorem nonzero (hf : Focus S P W R η d a b u) (hq : Control S P Q u K a b)
    {t : ℝ} (ht : t ∈ Icc a b) : (Q u).eval (t:ℂ) ≠ 0 := by
  intro he
  have h := (hq u hf.mem t ht).2.2 rfl
  rw [he, norm_zero, mul_zero] at h
  exact (hf.active t ht).not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h)

private theorem term_bounds (hk : 0 < K) (hf : Focus S P W R η d a b u)
    (hq : Control S P Q u K a b) (z : ℂ) (hz : z ∈ S) (hi : u.im < z.im)
    (t : ℝ) (ht : t ∈ Icc a b) (hη : 0 < η) :
    let E := η * (W-u.im + tailWeight d a b t)
    ‖term Q u z t‖ ≤ scale S K * E ∧ ‖termD Q u z t‖ ≤ scale S K * E := by
  intro E
  have hE : 0 ≤ E := mul_nonneg hη.le
    (add_nonneg (sub_nonneg.mpr hf.hi) (tail_pos _ _ _ _).le)
  have hu := nonzero hf hq ht
  have hU := (hq u hf.mem t ht).2.2 rfl
  have hz' := hq z hz t ht
  have h₁ : ‖term Q u z t‖ ≤ K^2 * E :=
    ratio_bound hk hE (hf.small z hz hi t ht) hz'.1 hU hu
  have h₂ := ratio_bound hk hE (hf.small z hz hi t ht) hz'.2.1 hU hu
  have h₃ : ‖(Q u).derivative.eval (t:ℂ) / (Q u).eval (t:ℂ)‖ ≤ K^2 := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hu), sq, mul_assoc]
    exact (hq u hf.mem t ht).2.1.trans (mul_le_mul_of_nonneg_left hU hk.le)
  have h₄ : ‖z-u‖ ≤ 2 * ∑ w ∈ S, ‖w‖ := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) hz
    · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) hf.mem
  constructor
  · refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hE)
    unfold scale
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · unfold termD
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul (term _ _ _ _) _]
    refine (add_le_add (add_le_add (mul_le_mul h₄ h₁ (norm_nonneg _) (by positivity)) h₂)
      (mul_le_mul h₁ h₃ (norm_nonneg _) (by positivity))).trans ?_
    unfold scale
    exact le_of_eq (by ring)

private theorem tiny (A W : ℝ) (ha : 0 ≤ A) (hw : 0 ≤ W) :
    ∃ η : ℝ, 0 < η ∧ ∀ X : ℝ, 0 ≤ X → X ≤ W+2 →
      A * (η*X) ≤ 1/2 ∧ A * (η*X) ≤ X/8 := by
  let D := 8 * (A+1) * (W+2)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨1/D, by positivity, ?_⟩
  intro X hx hX
  rw [one_div, ← div_eq_inv_mul, ← mul_div_assoc]
  constructor
  · apply (div_le_iff₀ hd).mpr
    apply (mul_le_mul_of_nonneg_left hX ha).trans
    unfold D
    nlinarith
  · apply (div_le_iff₀ hd).mpr
    have hD : 8*A ≤ D := by unfold D; nlinarith
    linarith [mul_le_mul_of_nonneg_right hD hx]

private theorem sum_bound {L : Finset ℂ} (hl : L ⊆ S) (f : ℂ → ℂ)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ z ∈ L, ‖f z‖ ≤ scale S K * e) :
    ‖∑ z ∈ L, f z‖ ≤ ((S.card : ℝ) * scale S K) * e := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul L _ _ h).trans ?_)
  rw [nsmul_eq_mul, mul_assoc (S.card:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hl)
    (mul_nonneg (scale_nn _ _) he)

private theorem with_error {p : ℂ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    {v v' : ℝ → ℂ} {c : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (v' t) t)
    (hbound : ∀ t ∈ Icc a b, ‖v t‖ ≤ 1/2 ∧ ‖v' t‖ ≤ (c + tailWeight d a b t)/8)
    (M : ℕ) (x : ℕ → ℝ) (hx : Monotone x) (hs : ∀ i, i ≤ M → x i ∈ Icc a b)
    (hne : ∀ i, i ≤ M → p.eval (x i:ℂ) ≠ 0)
    (g : ℕ → ℂ) (he : ∀ i, i ≤ M → g i = p.eval (x i:ℂ) * (1 + v (x i))) :
    (∀ i, i ≤ M → g i ≠ 0) ∧
      arcSum g M ≤ c*(b-a) + ((n:ℝ)*Real.pi + 2/d) := by
  have hsmall (i) (hi : i ≤ M) := (hbound (x i) (hs i hi)).1
  constructor
  · intro i hi
    rw [he i hi]
    apply mul_ne_zero (hne i hi)
    intro h
    have hb := hsmall i hi
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hb
    norm_num at hb
  · have hg : arcSum g M = arcSum (fun i => p.eval (x i:ℂ) * (1 + v (x i))) M := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [he i h.le, he (i+1) h]
    rw [hg]
    apply (arc_error _ _ _ hne hsmall).trans
    have hp' := (poly_arc p x hx M hne).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hp : (p.natDegree:ℝ) ≤ n) Real.pi_pos.le)
    have he' := variation hd hc hv (fun t ht => (hbound t ht).2) M x hx hs
    exact (add_le_add hp' he').trans (le_of_eq (by ring))

end Residual
open Residual

theorem residual_arc (S : Finset ℂ) (n : ℕ) (W K : ℝ) (hW : 0 ≤ W) (hK : 1 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (P Q : ℂ → Polynomial ℂ) (u : ℂ) (a b R : ℝ), Focus S P W R η d a b u →
      (Q u).natDegree ≤ n →
      (∀ z ∈ S, ∀ x ∈ Set.Icc a b, ‖(Q z).eval (x:ℂ)‖ ≤ K * ‖(P z).eval (x:ℂ)‖ ∧
        ‖(Q z).derivative.eval (x:ℂ)‖ ≤ K * ‖(P z).eval (x:ℂ)‖ ∧
        (z = u → ‖(P z).eval (x:ℂ)‖ ≤ K * ‖(Q z).eval (x:ℂ)‖)) →
      ∀ (M : ℕ) (x : ℕ → ℝ), Monotone x → (∀ i, i ≤ M → x i ∈ Set.Icc a b) →
        let g := fun i => (Q u).eval (x i:ℂ) +
          ∑ z ∈ S.filter (fun z => u.im < z.im),
            Complex.exp ((z-u)*x i) * (Q z).eval (x i:ℂ)
        (∀ i, i ≤ M → g i ≠ 0) ∧ arcSum g M ≤ (W-u.im)*(b-a) + C := by
  obtain ⟨η, hη, hsmall⟩ := tiny ((S.card:ℝ) * scale S K) W
    (mul_nonneg (Nat.cast_nonneg _) (scale_nn _ _)) hW
  refine ⟨η, hη, ?_⟩
  intro d hd
  refine ⟨(n:ℝ)*Real.pi + 2/d, by positivity, ?_⟩
  intro P Q u a b R hf hdeg hq M x hx hs g
  let L := S.filter (fun z => u.im < z.im)
  let v := fun t => ∑ z ∈ L, term Q u z t
  let v' := fun t => ∑ z ∈ L, termD Q u z t
  have hu (t) (ht : t ∈ Icc a b) := nonzero hf (Q := Q) hq ht
  have hv (t) (ht : t ∈ Icc a b) : HasDerivAt v (v' t) t :=
    HasDerivAt.fun_sum (fun z _ => term_deriv Q u z t (hu t ht))
  refine with_error hdeg hd (sub_nonneg.mpr hf.hi) hv ?_ M x hx hs
    (fun i hi => hu _ (hs i hi)) g ?_
  · intro t ht
    let X := W - u.im + tailWeight d a b t
    have hX : 0 ≤ X := add_nonneg (sub_nonneg.mpr hf.hi) (tail_pos _ _ _ _).le
    have he := mul_nonneg hη.le hX
    have hX' : X ≤ W + 2 := add_le_add (sub_le_self _ hf.lo) (tail_bound hd ht)
    have hsum := hsmall X hX hX'
    have hL : L ⊆ S := Finset.filter_subset _ _
    have hterm (z) (hz : z ∈ L) := term_bounds (zero_lt_one.trans_le hK) hf
      (Q := Q) hq z (hL hz) (Finset.mem_filter.mp hz).2 t ht hη
    exact ⟨(sum_bound hL (fun z => term Q u z t) he (fun z hz => (hterm z hz).1)).trans hsum.1,
      (sum_bound hL (fun z => termD Q u z t) he (fun z hz => (hterm z hz).2)).trans hsum.2⟩
  · intro i hi
    unfold g v term L
    rw [mul_add, mul_one, ← Finset.sum_div, mul_div_cancel₀ _ (hu _ (hs i hi))]

end NonnegativeControl
