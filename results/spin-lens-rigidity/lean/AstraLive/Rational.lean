import AstraLive.LensBase
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace SpectralGeometry.Spin
open Filter Set Topology Polynomial

namespace RationalAux

/-- The representing quotient only has to agree away from zeros of its denominator. -/
private def Fractional (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ[X], q ≠ 0 ∧ ∀ x : ℝ, q.eval x ≠ 0 → f x * q.eval x = p.eval x

private lemma frac_add {f g : ℝ → ℝ} (hf : Fractional f) (hg : Fractional g) :
    Fractional (fun x => f x + g x) := by
  obtain ⟨p,q,hq,he⟩ := hf
  obtain ⟨a,b,hb,ha⟩ := hg
  refine ⟨p*b+a*q,q*b,mul_ne_zero hq hb,?_⟩
  intro x h
  rw [eval_mul] at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  rw [eval_mul,eval_add,eval_mul,eval_mul,← he x h₁,← ha x h₂]
  ring

private lemma frac_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i, Fractional (f i)) : Fractional (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,one_ne_zero,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact frac_add (h i) ih

private lemma frac_div {f : ℝ → ℝ} (hf : Fractional f) (r : ℝ) :
    Fractional (fun x => f x / r) := by
  obtain ⟨p,q,hq,h⟩ := hf
  refine ⟨C r⁻¹ * p,q,hq,?_⟩
  intro x hx
  simp only [eval_mul,eval_C,← h x hx,div_eq_mul_inv]
  ring

private lemma off_roots {p : ℝ[X]} (hp : p ≠ 0) (c : ℝ) :
    ∀ᶠ x in 𝓝[≠] c, p.eval x ≠ 0 := by
  have ht : ∀ᶠ x in 𝓝[≠] c, ∀ y ∈ {z | p.IsRoot z}, x ≠ y := by
    apply (finite_setOfPred_isRoot hp).eventually_all.mpr
    intro y _
    by_cases h : c = y
    · subst y
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin h
  exact ht.mono fun x hx h => hx x h rfl

private lemma extend {f g : ℝ → ℝ} (hf : Fractional f) (hg : Fractional g)
    {S : Set ℝ} (hs : S.Infinite) (h : EqOn f g S) (c : ℝ) :
    f =ᶠ[𝓝[≠] c] g := by
  obtain ⟨p,q,hq,he⟩ := hf
  obtain ⟨a,b,hb,ha⟩ := hg
  have hp : p*b = a*q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (hs.sdiff ((finite_setOfPred_isRoot hq).union (finite_setOfPred_isRoot hb))).mono
    rintro x ⟨hx,hne⟩
    have h₁ : q.eval x ≠ 0 := fun hz => hne (Or.inl hz)
    have h₂ : b.eval x ≠ 0 := fun hz => hne (Or.inr hz)
    change (p*b).eval x = (a*q).eval x
    rw [eval_mul,eval_mul,← he x h₁,← ha x h₂,h hx]
    ring
  filter_upwards [off_roots hq c,off_roots hb c] with x h₁ h₂
  apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
  calc
    _ = (p*b).eval x := by rw [eval_mul,← he x h₁,mul_assoc]
    _ = (a*q).eval x := by rw [hp]
    _ = _ := by rw [eval_mul,← ha x h₂]; ring

private def piece (a b t x : ℝ) := t / ((x-a)*(x-b))

private lemma piece_rat (a b t : ℝ) : Fractional (piece a b t) := by
  refine ⟨C t,(X-C a)*(X-C b),mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b),?_⟩
  intro x hx
  simp only [eval_mul,eval_sub,eval_X,eval_C,piece] at hx ⊢
  exact div_mul_cancel₀ _ hx

private def series (q p s : ℤ) (x : ℝ) :=
  (∑ j ∈ Finset.range q.toNat, piece (pole q j) (pole q (p*j)) (weight q p s j) x) / (q:ℝ)

private lemma series_rat (q p s : ℤ) : Fractional (series q p s) := by
  unfold series
  apply frac_div
  exact frac_sum (Finset.range q.toNat) (fun j => piece (pole q j) (pole q (p*j)) (weight q p s j))
    (fun _ => piece_rat _ _ _)

private def arg (z : ℝ) := (1+z^2)/(2*z)

private lemma arg_infinite : (arg '' Ioo (0:ℝ) 1).Infinite := by
  apply Set.Infinite.image _ (Ioo_infinite zero_lt_one)
  intro z hz u hu he
  have hz₁ := hz.1
  have hu₁ := hu.1
  unfold arg at he
  field_simp at he
  have hm : z*u < 1 := (mul_lt_of_lt_one_right hz₁ hu.2).trans hz.2
  have hh : (z-u)*(1-z*u) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hm.ne'))

private lemma term_pair {z : ℝ} (hz : 0 < z) (a b t u : ℝ) :
    (t-z*u) / ((1-2*z*a+z^2)*(1-2*z*b+z^2)) +
    z*((u-z*t) / ((1-2*z*a+z^2)*(1-2*z*b+z^2))) =
      ((1-z^2)/(2*z)^2) * piece a b t (arg z) := by
  have hd (x : ℝ) : 1-2*z*x+z^2 = 2*z*(arg z - x) := by
    unfold arg
    field_simp
    ring
  rw [hd a,hd b,mul_mul_mul_comm (2*z) (arg z-a),← sq]
  simp only [piece,div_eq_mul_inv,mul_inv]
  ring

private lemma combine (q p s : ℤ) (hq : 0 < q) {z : ℝ} (hz : 0 < z) :
    gen q p s z + z * gen q p (-s) z =
      (2 * ((1-z^2)/(2*z)^2)) * series q p s (arg z) := by
  unfold gen series
  simp only [neg_neg]
  rw [mul_left_comm z, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [term_pair hz]
  rw [← Finset.mul_sum]
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp

private lemma series_eq {q r p u : ℤ} (hq : 0 < q) (hr : 0 < r)
    (h : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ z : ℝ, 0 < z → z < 1 →
      gen q p s z = gen r u s z) (s : ℤ) (hs : s = 1 ∨ s = -1) (c : ℝ) :
    series q p s =ᶠ[𝓝[≠] c] series r u s := by
  apply extend (series_rat _ _ _) (series_rat _ _ _) arg_infinite _ c
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  have hns : -s = 1 ∨ -s = -1 := by omega
  have hpos : 0 < 1-z^2 := by nlinarith
  apply mul_left_cancel₀ (show 2 * ((1-z^2)/(2*z)^2) ≠ 0 by positivity)
  rw [← combine q p s hq hz, ← combine r u s hr hz, h s hs z hz hz', h (-s) hns z hz hz']

private lemma factor_limit (a c : ℝ) :
    Tendsto (fun x => (x-c)/(x-a)) (𝓝[≠] c) (𝓝 (if a = c then 1 else 0)) := by
  have ht : Tendsto (fun x => x) (𝓝[≠] c) (𝓝 c) := nhdsWithin_le_nhds
  by_cases h : a = c
  · subst a
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (div_self (sub_ne_zero.mpr hx)).symm
  rw [ite_eq_right h]
  have hh := (ht.sub (tendsto_const_nhds (x := c))).div
    (ht.sub (tendsto_const_nhds (x := a))) (sub_ne_zero.mpr (Ne.symm h))
  simpa only [sub_self,zero_div] using! hh

private lemma double_limit (a b t c : ℝ) :
    Tendsto (fun x => (x-c)^2 * piece a b t x) (𝓝[≠] c)
      (𝓝 (if a = c ∧ b = c then t else 0)) := by
  have hh := ((factor_limit a c).mul (factor_limit b c)).mul (tendsto_const_nhds (x := t))
  have he : (if a = c then (1:ℝ) else 0) * (if b = c then 1 else 0) * t =
      (if a = c ∧ b = c then t else 0) := by
    by_cases ha : a = c <;> by_cases hb : b = c <;> simp [ha,hb]
  rw [he] at hh
  apply hh.congr
  intro x
  simp only [piece, div_eq_mul_inv, mul_inv]
  ring

private lemma simple_limit (a b t c : ℝ) :
    Tendsto (fun x => (x-c) * piece a b t x - (if a = c ∧ b = c then t else 0)/(x-c))
      (𝓝[≠] c) (𝓝 ((if a = c then t/(c-b) else 0) + (if b = c then t/(c-a) else 0))) := by
  have ht : Tendsto (fun x => x) (𝓝[≠] c) (𝓝 c) := nhdsWithin_le_nhds
  have hratio (u : ℝ) (hu : u ≠ c) :
      Tendsto (fun x => t/(x-u)) (𝓝[≠] c) (𝓝 (t/(c-u))) :=
    tendsto_const_nhds.div (ht.sub tendsto_const_nhds) (sub_ne_zero.mpr hu.symm)
  by_cases ha : a = c
  · subst a
    by_cases hb : b = c
    · subst b
      simp only [and_self, ↓reduceIte, sub_self, div_zero, add_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : x-c ≠ 0 := sub_ne_zero.mpr hx
      unfold piece
      field_simp
      ring
    simp only [hb, and_false, ↓reduceIte, zero_div, sub_zero, add_zero]
    apply (hratio b hb).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold piece
    rw [← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr hx)]
  by_cases hb : b = c
  · subst b
    simp only [ha, false_and, ↓reduceIte, zero_div, sub_zero, zero_add]
    apply (hratio a ha).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    unfold piece
    rw [mul_comm (x-a), ← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.mpr hx)]
  simp only [ha, hb, false_and, ↓reduceIte, zero_div, sub_zero, zero_add]
  have hh := (factor_limit a c).mul (hratio b hb)
  rw [ite_eq_right ha,zero_mul] at hh
  apply hh.congr
  intro x
  simp only [piece, div_eq_mul_inv, mul_inv]
  ring

private lemma series_double (q p s : ℤ) (c : ℝ) :
    Tendsto (fun x => (x-c)^2 * series q p s x) (𝓝[≠] c) (𝓝 (dbl q p s c / q)) := by
  have hh := (tendsto_finsetSum (Finset.range q.toNat) (fun j _ =>
    double_limit (pole q j) (pole q (p*j)) (weight q p s j) c)).div_const (q:ℝ)
  simp only [← Finset.mul_sum] at hh
  unfold series dbl
  simpa only [← mul_div_assoc] using hh

private lemma sum_divide (s : Finset ℕ) (f : ℕ → ℝ) (r : ℝ) :
    ∑ i ∈ s, f i / r = (∑ i ∈ s, f i) / r := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma series_simple (q p s : ℤ) (c : ℝ) :
    Tendsto (fun x => (x-c) * series q p s x - (dbl q p s c / q) / (x-c))
      (𝓝[≠] c) (𝓝 ((front q p s c + back q p s c)/q)) := by
  have hh := (tendsto_finsetSum (Finset.range q.toNat) (fun j _ =>
    simple_limit (pole q j) (pole q (p*j)) (weight q p s j) c)).div_const (q:ℝ)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_divide] at hh
  unfold series dbl front back
  apply hh.congr
  intro x
  ring

end RationalAux

open RationalAux in
theorem poles_equal {q r p u : ℤ} (hq : 0 < q) (hr : 0 < r)
    (h : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ z : ℝ, 0 < z → z < 1 →
      gen q p s z = gen r u s z)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (c : ℝ) :
    dbl q p s c / q = dbl r u s c / r ∧
    (front q p s c + back q p s c) / q = (front r u s c + back r u s c) / r := by
  have he := series_eq hq hr h s hs c
  have hd : dbl q p s c / q = dbl r u s c / r := by
    refine tendsto_nhds_unique (series_double q p s c) ((series_double r u s c).congr' ?_)
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨hd,?_⟩
  refine tendsto_nhds_unique (series_simple q p s c) ((series_simple r u s c).congr' ?_)
  filter_upwards [he] with x hx
  rw [hd,hx]

end SpectralGeometry.Spin
