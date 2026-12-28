import AstraLive.Base
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

def rhs (c : ℝ) (b : ℕ → ℝ) (S : ℝ) (n : ℕ) : ℝ := (1 + sign n) * c / rate n - b n * φ n S
def pair (q a : ℕ → ℝ) : ℝ := ∑' n, q n * a n
def Dual (c : ℝ) (b : ℕ → ℝ) (S : ℝ) : Prop :=
  ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
    (∀ i : Bool, ∀ s ∈ Icc 0 S, 0 ≤ poly q i s) → 0 ≤ pair q (rhs c b S)
def Dom (c : ℝ) (b : ℕ → ℝ) (S C : ℝ) : Prop :=
  ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
    pair q (rhs c b S) ≤ C * ((∫ s in Icc (0:ℝ) S, max (poly q false s) 0) +
      (∫ s in Icc (0:ℝ) S, max (poly q true s) 0))

namespace Sep
variable {c S T : ℝ} {q b : ℕ → ℝ}

lemma phi_pos (n : ℕ) (s : ℝ) : 0 < φ n s := Real.exp_pos _
lemma phi_anti (n : ℕ) : Antitone (φ n) :=
  fun _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (sq_nonneg _)))
lemma phi_cont (n : ℕ) : Continuous (φ n) :=
  (continuous_const.mul continuous_id).rexp

lemma finite_poly (hf : (Function.support q).Finite) (i : Bool) (s : ℝ) :
    poly q i s = ∑ n ∈ hf.toFinset, (if i then sign n else 1) * q n * φ n s := by
  refine tsum_eq_sum fun n hn => ?_
  have : q n = 0 := not_ne_iff.mp (fun h => hn (hf.mem_toFinset.mpr h))
  simp [this]

lemma poly_cts (hf : (Function.support q).Finite) (i : Bool) : Continuous (poly q i) := by
  simp_rw [funext (finite_poly hf i)]
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (phi_cont _)

lemma int_of_support {μ : Measure ℝ} [IsFiniteMeasure μ] (hs : μ (Icc 0 T)ᶜ = 0)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f μ := by
  have h : ∀ᵐ s ∂μ, s ∈ Icc 0 T := ae_iff.mpr hs
  have hi := (hf.integrableOn_Icc (a := 0) (b := T) (μ := μ)).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem h] at hi

lemma poly_int (hf : (Function.support q).Finite) (i : Bool)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hs : μ (Icc 0 T)ᶜ = 0) :
    (∫ s, poly q i s ∂μ) =
      ∑ n ∈ hf.toFinset, (if i then sign n else 1) * q n * (∫ s, φ n s ∂μ) := by
  simp_rw [finite_poly hf i]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun n _ => (int_of_support hs (phi_cont n)).const_mul _

lemma pair_int {μ : Bool → Measure ℝ} (hm : Feasible c b T μ)
    (hf : (Function.support q).Finite) (h0 : q 0 = 0) :
    pair q (rhs c b T) =
      (∫ s, poly q false s ∂μ false) + (∫ s, poly q true s ∂μ true) := by
  have : ∀ i, IsFiniteMeasure (μ i) := fun i => (hm.1 i).1
  rw [poly_int hf false (hm.1 false).2, poly_int hf true (hm.1 true).2, ← Finset.sum_add_distrib,
      pair, tsum_eq_sum (s := hf.toFinset)]
  · apply Finset.sum_congr rfl
    intro n hn
    have hp : 0 < n := Nat.pos_of_ne_zero fun h => (hf.mem_toFinset.mp hn) (h ▸ h0)
    unfold rhs
    rw [← hm.2 n hp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  · intro n hn
    rw [not_ne_iff.mp (fun (h : q n ≠ 0) => hn (hf.mem_toFinset.mpr h)), zero_mul]

theorem feasible_dual {μ : Bool → Measure ℝ} (hm : Feasible c b T μ) : Dual c b T := by
  intro q hf h0 hp
  rw [pair_int hm hf h0]
  have h (i : Bool) : 0 ≤ ∫ s, poly q i s ∂μ i := by
    apply integral_nonneg_of_ae
    filter_upwards [show ∀ᵐ s ∂μ i, s ∈ Icc 0 T from ae_iff.mpr (hm.1 i).2] with s hs
    exact hp i s hs
  exact add_nonneg (h _) (h _)

def area (q : ℕ → ℝ) (S : ℝ) (i : Bool) := ∫ s in Icc 0 S, poly q i s

lemma area_calc (hf : (Function.support q).Finite) (h0 : q 0 = 0) (i : Bool)
    (hS : 0 ≤ S) : area q S i = ∑ n ∈ hf.toFinset,
      (if i then sign n else 1) * q n * ((1 - φ n S) / rate n) := by
  unfold area
  rw [poly_int (T := S) hf i (by simp [Measure.restrict_apply])]
  apply Finset.sum_congr rfl
  intro n hn
  have hp : 0 < n := Nat.pos_of_ne_zero fun h => (hf.mem_toFinset.mp hn) (h ▸ h0)
  have hr : 0 < rate n := by unfold rate; positivity
  change _ * (∫ s in Icc 0 S, φ n s) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hS]
  unfold φ
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hr.ne'), integral_exp,
    mul_zero, Real.exp_zero, smul_eq_mul]
  ring

def damp (q a : ℕ → ℝ) (S : ℝ) := ∑' n, q n * a n * φ n S

lemma steady (hf : (Function.support q).Finite) (h0 : q 0 = 0) (hS : 0 ≤ S) :
    pair q (rhs c b S) =
      c * (area q S false + area q S true) + damp q (rhs c b 0) S := by
  have hz (n : ℕ) (hn : n ∉ hf.toFinset) : q n = 0 :=
    not_ne_iff.mp (fun h => hn (hf.mem_toFinset.mpr h))
  rw [area_calc hf h0 false hS, area_calc hf h0 true hS, ← Finset.sum_add_distrib,
    Finset.mul_sum, damp, tsum_eq_sum (s := hf.toFinset) (fun n hn => by simp [hz n hn]),
    ← Finset.sum_add_distrib, pair, tsum_eq_sum (s := hf.toFinset) (fun n hn => by simp [hz n hn])]
  apply Finset.sum_congr rfl
  intro n _
  simp [rhs, φ]
  ring

lemma difference (hf : (Function.support q).Finite) :
    pair q (rhs c b T) = pair q (rhs c b S) + (damp q b S - damp q b T) := by
  have hz (n : ℕ) (hn : n ∉ hf.toFinset) : q n = 0 :=
    not_ne_iff.mp (fun h => hn (hf.mem_toFinset.mpr h))
  unfold pair damp
  rw [tsum_eq_sum (s := hf.toFinset) (fun n hn => by simp [hz n hn]),
    tsum_eq_sum (s := hf.toFinset) (fun n hn => by simp [hz n hn]),
    tsum_eq_sum (s := hf.toFinset) (fun n hn => by simp [hz n hn]),
    tsum_eq_sum (s := hf.toFinset) (fun n hn => by simp [hz n hn]),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold rhs; ring

end Sep
end HeatBoundary
