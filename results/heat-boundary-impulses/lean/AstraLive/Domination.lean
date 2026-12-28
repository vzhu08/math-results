import AstraLive.Moments
import AstraLive.Probe
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace DomAux

def mass (q : ℕ → ℝ) (d : ℝ) := ∫ s in Icc (0 : ℝ) d, |poly q false s|
def part (q : ℕ → ℝ) (i : Bool) (d : ℝ) :=
  ∫ s in Icc (0 : ℝ) d, max (poly q i s) 0
def P (q : ℕ → ℝ) (d : ℝ) := part q false d + part q true d
def bank (q : ℕ → ℝ) (d : ℝ) :=
  (∫ s in Icc (0 : ℝ) d, poly q false s) + (∫ s in Icc (0 : ℝ) d, poly q true s)

lemma mass_nonneg (q : ℕ → ℝ) (d : ℝ) : 0 ≤ mass q d :=
  integral_nonneg fun _ => abs_nonneg _
lemma part_nonneg (q : ℕ → ℝ) (i : Bool) (d : ℝ) : 0 ≤ part q i d :=
  integral_nonneg fun _ => le_max_right _ _
lemma part_le (q : ℕ → ℝ) (i : Bool) (d : ℝ) : part q i d ≤ P q d := by
  cases i
  · exact le_add_of_nonneg_right (part_nonneg ..)
  · exact le_add_of_nonneg_left (part_nonneg ..)

lemma phi_pos (n : ℕ) (s : ℝ) : 0 < φ n s := Real.exp_pos _
lemma phi_add (n : ℕ) (s d : ℝ) : φ n (s+d) = φ n s * φ n d := by
  simp only [φ, mul_add, Real.exp_add]
lemma phi_cont (n : ℕ) : Continuous (φ n) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)
lemma phi_integral (n : ℕ) (hn : 0 < n) {d : ℝ} (hd : 0 ≤ d) :
    (∫ s in Icc (0 : ℝ) d, φ n s) = (1 - φ n d) / rate n := by
  have h : 0 < rate n := by unfold rate; positivity
  unfold φ
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr h.ne'),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

variable {q : ℕ → ℝ} {F : Finset ℕ}

lemma fin_poly (hf : ∀ n ∉ F, q n = 0) (i : Bool) (s : ℝ) :
    poly q i s = ∑ n ∈ F, (if i then sign n else 1) * q n * φ n s :=
  tsum_eq_sum (fun n hn => by rw [hf n hn, mul_zero, zero_mul])

lemma fin_pair (hf : ∀ n ∉ F, q n = 0) (a : ℕ → ℝ) :
    pair q a = ∑ n ∈ F, q n * a n :=
  tsum_eq_sum (fun n hn => by rw [hf n hn, zero_mul])

lemma poly_cont (hf : ∀ n ∉ F, q n = 0) (i : Bool) : Continuous (poly q i) := by
  rw [funext (fin_poly hf i)]
  exact continuous_finsetSum F (fun n _ => continuous_const.mul (phi_cont n))

lemma int_finite (hf : ∀ n ∉ F, q n = 0) (i : Bool) (d : ℝ) :
    (∫ s in Icc (0 : ℝ) d, poly q i s) =
      ∑ n ∈ F, (if i then sign n else 1) * q n * (∫ s in Icc (0 : ℝ) d, φ n s) := by
  simp_rw [fin_poly hf i]
  rw [integral_finsetSum F (f := fun n s => (if i then sign n else 1) * q n * φ n s)
    (fun n _ => ((phi_cont n).integrableOn_Icc : IntegrableOn (φ n) (Icc 0 d)).const_mul _)]
  simp_rw [integral_const_mul]

lemma split_pair (hf : ∀ n ∉ F, q n = 0) (h0 : q 0 = 0)
    (c : ℝ) (b : ℕ → ℝ) (S : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    pair q (rhs c b (S+d)) =
      c * bank q d + pair q (fun n => φ n d * rhs c b S n) := by
  unfold bank
  rw [fin_pair hf, int_finite hf, int_finite hf, fin_pair hf,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, h0]
  simp only [Bool.false_eq_true, ite_false, ite_true, phi_integral n hn hd, rhs, phi_add]
  ring

lemma mass_mono (hf : ∀ n ∉ F, q n = 0) {x y : ℝ} (h : x ≤ y) :
    mass q x ≤ mass q y := by
  exact setIntegral_mono_set (poly_cont hf false).abs.integrableOn_Icc
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => ⟨hx.1, hx.2.trans h⟩)

lemma part_mono (hf : ∀ n ∉ F, q n = 0) (i : Bool) {x y : ℝ} (h : x ≤ y) :
    part q i x ≤ part q i y := by
  exact setIntegral_mono_set ((poly_cont hf i).max continuous_const).integrableOn_Icc
    (Eventually.of_forall fun _ => le_max_right _ _)
    (Eventually.of_forall fun _ hx => ⟨hx.1, hx.2.trans h⟩)

lemma absorb (hf : ∀ n ∉ F, q n = 0) {x y : ℝ} (h : x ≤ y) :
    bank q x + mass q x ≤ 2 * P q y := by
  have h₀ : (∫ s in Icc (0 : ℝ) x, poly q false s) + mass q x = 2 * part q false x := by
    unfold mass part
    rw [← integral_add (poly_cont hf false).integrableOn_Icc
      (poly_cont hf false).abs.integrableOn_Icc, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    rcases le_total 0 (poly q false s) with hs | hs
    · rw [abs_of_nonneg hs, max_eq_left hs]
      ring
    rw [abs_of_nonpos hs, max_eq_right hs]
    ring
  have h₁ : (∫ s in Icc (0 : ℝ) x, poly q true s) ≤ part q true x := by
    exact integral_mono (poly_cont hf true).integrableOn_Icc
      ((poly_cont hf true).max continuous_const).integrableOn_Icc (fun _ => le_max_left _ _)
  unfold bank P
  linarith [part_mono hf false h, part_mono hf true h, part_nonneg q true x]

end DomAux
open DomAux

namespace DomAux

lemma decay {n : ℕ} (hn : 0 < n) : 1 ≤ rate n := by
  have h : (1 : ℝ) ≤ ↑n := by exact_mod_cast hn
  unfold rate
  nlinarith [Real.two_le_pi, mul_le_mul h Real.two_le_pi (by norm_num) (by positivity)]

lemma rhs_bound {c : ℝ} (hc : 0 < c) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → |rhs c b 0 n| ≤ M := by
  obtain ⟨K, hK⟩ := hb.norm.bddAbove_range
  have hkb (n : ℕ) : |b n| ≤ K := by
    rw [← Real.norm_eq_abs]
    exact hK (mem_range_self n)
  have hk := (abs_nonneg _).trans (hkb 0)
  refine ⟨2*c + K, by positivity, ?_⟩
  intro n hn
  have hsig : |sign n| = 1 := by simp [sign, abs_pow]
  have hnum : |1 + sign n| ≤ 2 := by
    have := abs_add_le (1 : ℝ) (sign n)
    rw [hsig, abs_one] at this
    linarith
  have h := decay hn
  have hr : 0 < rate n := lt_of_lt_of_le zero_lt_one h
  simp only [rhs, φ, mul_zero, Real.exp_zero, mul_one]
  apply le_trans (b := |(1 + sign n) * c / rate n| + |b n|) (by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le ((1 + sign n) * c / rate n) 0 (b n))
  apply add_le_add _ (hkb n)
  rw [abs_div, abs_mul, abs_of_pos hc, abs_of_pos hr]
  exact (div_le_self (by positivity) h).trans (mul_le_mul_of_nonneg_right hnum hc.le)

lemma phi_large {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 1 ≤ S) :
    φ n S * S ≤ φ n 1 := by
  have h : S ≤ Real.exp (rate n * (S-1)) :=
    le_trans (by nlinarith [decay hn]) (Real.add_one_le_exp _)
  calc
    _ ≤ φ n S * Real.exp (rate n * (S-1)) := mul_le_mul_of_nonneg_left h (phi_pos ..).le
    _ = _ := by
      unfold φ
      rw [← Real.exp_add]
      congr 1
      ring

lemma weighted_sum {B : ℕ → ℝ} (hB : Bound B) {d : ℝ} (hd : 0 < d)
    {x : ℝ} (hx : 0 ≤ x) (F : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ n ∈ F, f n ≤ B n * φ n d * x) :
    ∑ n ∈ F, f n ≤ (∑' n, B n * φ n d) * x := by
  apply (Finset.sum_le_sum h).trans
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((hB.2 d hd).sum_le_tsum F
    (fun n _ => mul_nonneg (hB.1 n) (phi_pos ..).le)) hx

lemma large_remainder {c : ℝ} (hc : 0 < c) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
      pair q (fun n => φ n S * rhs c b 0 n) ≤ c * mass q S := by
  obtain ⟨M, hM, hm⟩ := rhs_bound hc hb
  obtain ⟨B, hB, hprobe⟩ := probe_bound 1 zero_lt_one
  let A := ∑' n, B n * φ n 1
  have hA : 0 ≤ A := tsum_nonneg (fun n => mul_nonneg (hB.1 n) (phi_pos ..).le)
  let S := 1 + M * A / c
  have hS : 1 ≤ S := le_add_of_nonneg_right (by positivity)
  have hpos : 0 < S := zero_lt_one.trans_le hS
  refine ⟨S, hS, ?_⟩
  intro q hq h0
  classical
  let F := hq.toFinset
  have hf : ∀ n ∉ F, q n = 0 := by simp [F, Function.mem_support]
  have hmass := mass_nonneg q 1
  have hprod : M * A ≤ c * S := by
    dsimp [S]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
    linarith
  apply le_of_mul_le_mul_right _ hpos
  rw [fin_pair hf, Finset.sum_mul]
  calc
    _ ≤ A * (mass q 1 * M) := by
      apply weighted_sum hB zero_lt_one (mul_nonneg hmass hM)
      intro n hn
      have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => by
        subst n
        exact (hq.mem_toFinset.mp hn) h0)
      have hφ := (phi_pos n S).le
      have hlim : |q n| ≤ B n * mass q 1 := hprobe q hq h0 n
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (phi_pos n S)]
      calc
        _ = |q n| * (φ n S * S) * |rhs c b 0 n| := by ring
        _ ≤ (B n * mass q 1) * φ n 1 * M :=
          mul_le_mul (mul_le_mul hlim (phi_large hn' hS) (mul_nonneg hφ hpos.le)
            (mul_nonneg (hB.1 n) hmass)) (hm n hn') (abs_nonneg _)
              (mul_nonneg (mul_nonneg (hB.1 n) hmass) (phi_pos ..).le)
        _ = _ := by ring
    _ = M * A * mass q 1 := by ring
    _ ≤ c * S * mass q S := mul_le_mul hprod (mass_mono hf hS) hmass (by positivity)
    _ = _ := by ring

end DomAux

theorem dom_large {c : ℝ} (hc : 0 < c) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∃ S : ℝ, 0 < S ∧ ∃ C : ℝ, 0 ≤ C ∧ Dom c b S C := by
  obtain ⟨S, hS, h⟩ := large_remainder hc hb
  have hs : 0 < S := zero_lt_one.trans_le hS
  refine ⟨S, hs, 2*c, by positivity, ?_⟩
  intro q hq h0
  classical
  have hf : ∀ n ∉ hq.toFinset, q n = 0 := by simp [Function.mem_support]
  have H := split_pair hf h0 c b 0 hs.le
  rw [zero_add] at H
  rw [H]
  change _ ≤ 2*c * P q S
  have ha := mul_le_mul_of_nonneg_left (absorb hf (le_refl S)) hc.le
  linarith [h q hq h0]

namespace DomAux

lemma phi_lipschitz {z x u δ : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hx : 2*u ≤ x)
    (hxz : x ≤ z) (hz : z - x ≤ δ) (n : ℕ) :
    |φ n z - φ n x| ≤ φ n u * (δ/u) := by
  have hr : 0 ≤ rate n := sq_nonneg _
  have h₁ : φ n z ≤ φ n x := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hxz (neg_nonpos.mpr hr))
  have h₂ : 1 - φ n (z - x) ≤ rate n * δ := by
    unfold φ
    nlinarith [Real.add_one_le_exp (-rate n * (z - x))]
  have h₃ : φ n x * (rate n * u) ≤ φ n u := by
    calc
      _ ≤ φ n x * Real.exp (rate n * u) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (rate n * u)])
          (phi_pos ..).le
      _ ≤ _ := by
        unfold φ
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub]
  calc
    _ = φ n x * (1 - φ n (z - x)) := by
      rw [mul_sub, mul_one, ← phi_add, show x + (z - x) = z by ring]
    _ ≤ φ n x * (rate n * δ) := mul_le_mul_of_nonneg_left h₂ (phi_pos ..).le
    _ = (φ n x * (rate n * u)) * (δ/u) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)

lemma uniform_modulus {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
      ∀ δ : ℝ, 0 < δ → δ ≤ d/2 → ∀ z : ℝ, d ≤ z → ∀ x ∈ Icc (z-δ) z,
      ∀ i : Bool, poly q i z - poly q i x ≤ K * δ * mass q d := by
  obtain ⟨B, hB, hprobe⟩ := probe_bound d hd
  let u := d/4
  have hu : 0 < u := by unfold u; positivity
  let A := ∑' n, B n * φ n u
  have hA : 0 ≤ A := tsum_nonneg (fun n => mul_nonneg (hB.1 n) (phi_pos ..).le)
  refine ⟨A/u, by positivity, ?_⟩
  intro q hq h0 δ hδ hδ' z hz x hx i
  classical
  have hf : ∀ n ∉ hq.toFinset, q n = 0 := by simp [Function.mem_support]
  have hm := mass_nonneg q d
  rw [fin_poly hf, fin_poly hf, ← Finset.sum_sub_distrib]
  calc
    _ ≤ A * (mass q d * (δ/u)) := by
      apply weighted_sum hB hu (by positivity)
      intro n _
      have hsig : |(if i then sign n else 1 : ℝ)| = 1 := by
        cases i <;> simp [sign, abs_pow]
      have hφ := phi_lipschitz hu hδ.le (show 2*u ≤ x by
        unfold u
        linarith [hx.1]) hx.2 (by linarith [hx.1]) n
      have hlim : |q n| ≤ B n * mass q d := hprobe q hq h0 n
      rw [← mul_sub]
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul, hsig, one_mul]
      exact (mul_le_mul hlim hφ (abs_nonneg _) (mul_nonneg (hB.1 n) hm)).trans_eq (by ring)
    _ = _ := by ring

lemma point_bound {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
      ∀ δ : ℝ, 0 < δ → δ ≤ d/2 → ∀ L z : ℝ, z ∈ Icc d L → ∀ i : Bool,
        poly q i z ≤ P q L / δ + K * δ * mass q d := by
  obtain ⟨K, hK, h⟩ := uniform_modulus hd
  refine ⟨K, hK, ?_⟩
  intro q hq h0 δ hδ hδ' L z hz i
  have hz' := h q hq h0 δ hδ hδ' z hz.1
  classical
  have hf : ∀ n ∉ hq.toFinset, q n = 0 := by simp [Function.mem_support]
  have hp : Continuous (fun s => max (poly q i s) 0) := (poly_cont hf i).max continuous_const
  have H : (∫ _s in Icc (z - δ) z, poly q i z - K * δ * mass q d) ≤ P q L := by
    calc
      _ ≤ ∫ s in Icc (z - δ) z, max (poly q i s) 0 := by
        apply setIntegral_mono_on continuous_const.integrableOn_Icc hp.integrableOn_Icc
          measurableSet_Icc
        intro s hs
        exact le_trans (by linarith [hz' s hs i]) (le_max_left _ _)
      _ ≤ part q i L := by
        apply setIntegral_mono_set hp.integrableOn_Icc (Eventually.of_forall fun _ => le_max_right _ _)
        exact Eventually.of_forall fun _ hs =>
          ⟨le_trans (by linarith [hz.1]) hs.1, hs.2.trans hz.2⟩
      _ ≤ _ := part_le q i L
  rw [setIntegral_const, Real.volume_real_Icc, show z - (z - δ) = δ by ring,
    max_eq_left hδ.le, smul_eq_mul] at H
  rw [← sub_le_iff_le_add, le_div_iff₀ hδ, mul_comm]
  exact H

lemma integrable_on_measure {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ}
    (hs : μ (Icc (0 : ℝ) T)ᶜ = 0) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have h : IntegrableOn f (Icc 0 T) μ := hf.integrableOn_Icc
  unfold IntegrableOn at h
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)] at h
  exact h

lemma int_shift {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ}
    (hs : μ (Icc (0 : ℝ) T)ᶜ = 0) {F : Finset ℕ} {q : ℕ → ℝ}
    (hf : ∀ n ∉ F, q n = 0) (d : ℝ) (i : Bool) :
    (∫ s, poly q i (s+d) ∂μ) =
      ∑ n ∈ F, ((if i then sign n else 1) * q n * φ n d) * (∫ s, φ n s ∂μ) := by
  have hp (s : ℝ) : poly q i (s+d) =
      ∑ n ∈ F, ((if i then sign n else 1) * q n * φ n d) * φ n s := by
    rw [fin_poly hf]
    apply Finset.sum_congr rfl
    intro n _
    rw [phi_add]
    ring
  simp_rw [hp]
  rw [integral_finsetSum F (f := fun n s => ((if i then sign n else 1) * q n * φ n d) * φ n s)
    (fun n _ => (integrable_on_measure hs (phi_cont n)).const_mul _)]
  simp_rw [integral_const_mul]

lemma pair_shift {F : Finset ℕ} {q : ℕ → ℝ} (hq : ∀ n ∉ F, q n = 0) (h0 : q 0 = 0)
    {c T : ℝ} {b : ℕ → ℝ} {μ : Bool → Measure ℝ}
    (hf : Feasible c b T μ) (d : ℝ) :
    pair q (fun n => φ n d * rhs c b T n) =
      (∫ s, poly q false (s+d) ∂μ false) + (∫ s, poly q true (s+d) ∂μ true) := by
  have (i : Bool) : IsFiniteMeasure (μ i) := (hf.1 i).1
  rw [fin_pair hq, int_shift (hf.1 false).2 hq, int_shift (hf.1 true).2 hq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, h0]
  rw [rhs, ← hf.2 n hn]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  ring

lemma int_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {T : ℝ}
    (hs : μ (Icc (0 : ℝ) T)ᶜ = 0) {F : Finset ℕ} {q : ℕ → ℝ}
    (hq : ∀ n ∉ F, q n = 0) {d r : ℝ} {i : Bool}
    (h : ∀ z ∈ Icc d (T+d), poly q i z ≤ r) :
    (∫ s, poly q i (s+d) ∂μ) ≤ μ.real univ * r := by
  have hp : Continuous (fun s => poly q i (s+d)) :=
    (poly_cont hq i).comp (continuous_id.add continuous_const)
  rw [← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (integrable_on_measure hs hp) (integrable_const _)
  filter_upwards [show ∀ᵐ s ∂μ, s ∈ Icc (0 : ℝ) T from ae_iff.mpr hs] with s hs'
  exact h _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩

end DomAux

theorem dom_later {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {b : ℕ → ℝ} {μ : Bool → Measure ℝ}
    (hf : Feasible c b T μ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ Dom c b (T+d) C := by
  obtain ⟨K, hK, h⟩ := point_bound hd
  have (i : Bool) : IsFiniteMeasure (μ i) := (hf.1 i).1
  let M := (μ false).real univ + (μ true).real univ
  have hM : 0 ≤ M := add_nonneg measureReal_nonneg measureReal_nonneg
  let δ := min (d/2) (c / (1 + M * K))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ d/2 := min_le_left _ _
  have hsmall : M * K * δ ≤ c := by
    have hδ'' : δ ≤ c/(1+M*K) := min_le_right _ _
    have hsmall := (le_div_iff₀ (by positivity)).mp hδ''
    linarith
  refine ⟨2*c + M / δ, by positivity, ?_⟩
  intro q hq h0
  classical
  have hF : ∀ n ∉ hq.toFinset, q n = 0 := by simp [Function.mem_support]
  have Hp (i : Bool) : (∫ s, poly q i (s+d) ∂μ i) ≤
      (μ i).real univ * (P q (T+d) / δ + K * δ * mass q d) :=
    int_bound (hf.1 i).2 hF (fun z hz => h q hq h0 δ hδ hδ' _ z hz i)
  have H : pair q (fun n => φ n d * rhs c b T n) ≤
      (M / δ) * P q (T+d) + c * mass q d := by
    rw [pair_shift hF h0 hf]
    apply (add_le_add (Hp false) (Hp true)).trans
    rw [← add_mul]
    change M * _ ≤ _
    calc
      _ = (M / δ) * P q (T+d) + (M * K * δ) * mass q d := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall (mass_nonneg ..))
  rw [split_pair hF h0 c b T hd.le]
  change _ ≤ (2*c + M / δ) * P q (T+d)
  have ha := mul_le_mul_of_nonneg_left (absorb hF (show d ≤ T+d by linarith)) hc.le
  linarith

end HeatBoundary
