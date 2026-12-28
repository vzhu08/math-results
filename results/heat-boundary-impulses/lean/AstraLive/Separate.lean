import AstraLive.Moments
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Sep

/-- A separating polynomial pair normalized on the entire interval of
nonnegativity. The same majorant must work as S increases to T. -/
structure Test (c : ℝ) (b B : ℕ → ℝ) (S : ℝ) (q : ℕ → ℝ) : Prop where
  fin : (Function.support q).Finite
  zero : q 0 = 0
  nonneg : ∀ i : Bool, ∀ s ∈ Icc 0 S, 0 ≤ poly q i s
  sep : pair q (rhs c b S) < 0
  norm : area q S false + area q S true = 1
  bd : ∀ n, |q n| ≤ B n

def ProbeAt (d : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
    ∀ n : ℕ, |q n| ≤ B n * ∫ s in Icc (0 : ℝ) d, |poly q false s|

variable {c T S d : ℝ} {b B q : ℕ → ℝ}

lemma normalize (hB : Bound B) (hb : ProbeAt d B) (hd : d ≤ S)
    (bad : ¬ Dual c b S) : ∃ q, Test c b B S q := by
  unfold Dual at bad
  push Not at bad
  obtain ⟨q, hf, h0, hp, hn⟩ := bad
  let A := area q S false + area q S true
  have hle : (∫ s in Icc (0:ℝ) d, |poly q false s|) ≤ A := by
    calc
      _ = ∫ s in Icc (0:ℝ) d, poly q false s := by
        exact setIntegral_congr_fun measurableSet_Icc fun s hs =>
          abs_of_nonneg (hp _ _ ⟨hs.1, hs.2.trans hd⟩)
      _ ≤ area q S false := by
        apply setIntegral_mono_set (poly_cts hf false).integrableOn_Icc
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact hp _ _ hs
        · exact Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans hd⟩
      _ ≤ A := le_add_of_nonneg_right (setIntegral_nonneg measurableSet_Icc (hp true))
  have hbound (n : ℕ) : |q n| ≤ B n * A :=
    (hb q hf h0 n).trans (mul_le_mul_of_nonneg_left hle (hB.1 n))
  have ha : 0 < A := by
    by_contra! h
    have hz (n : ℕ) : q n = 0 :=
      abs_nonpos_iff.mp ((hbound n).trans (mul_nonpos_of_nonneg_of_nonpos (hB.1 n) h))
    simp [pair, hz] at hn
  let r := fun n => A⁻¹ * q n
  have pr (i : Bool) (s : ℝ) : poly r i s = A⁻¹ * poly q i s := by
    unfold poly
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by unfold r; ring
  refine ⟨r, ?_, by simp [r,h0], fun i s hs => ?_, ?_, ?_, fun n => ?_⟩
  · apply hf.subset
    intro n h
    exact fun hq => h (by simp [r,hq])
  · rw [pr]
    exact mul_nonneg (inv_nonneg.mpr ha.le) (hp i s hs)
  · have hr : pair r (rhs c b S) = A⁻¹ * pair q (rhs c b S) := by
      unfold pair
      rw [← tsum_mul_left]
      exact tsum_congr fun n => mul_assoc _ _ _
    rw [hr]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr ha) hn
  · unfold area
    simp_rw [pr, integral_const_mul]
    rw [← mul_add]
    exact inv_mul_cancel₀ ha.ne'
  · rw [show r n = A⁻¹ * q n from rfl, abs_mul, abs_of_pos (inv_pos.mpr ha),
      inv_mul_eq_div]
    exact (div_le_iff₀ ha).mpr (hbound n)

structure Family (c T : ℝ) (b B q : ℕ → ℝ) (S : ℕ → ℝ) (r : ℕ → ℕ → ℝ) : Prop where
  pos : 0 < T
  left : ∀ k, T / 2 ≤ S k
  right : ∀ k, S k < T
  time : Tendsto S atTop (𝓝 T)
  bound : Bound B
  test : ∀ k, Test c b B (S k) (r k)
  lim : ∀ n, Tendsto (fun k => r k n) atTop (𝓝 (q n))
  bd : ∀ n, |q n| ≤ B n

theorem extract (ht : 0 < T) (hB : Bound B) (hp : ProbeAt (T/2) B)
    (hmin : ∀ S, 0 < S → S < T → ¬ Dual c b S) :
    ∃ q S r, Family c T b B q S r := by
  obtain ⟨u, _, hu, hlu⟩ := exists_seq_strictMono_tendsto T
  let v : ℕ → ℝ := fun k => max (T/2) (u k)
  have hv (k : ℕ) : v k < T := max_lt (half_lt_self ht) (hu k)
  have hd (k : ℕ) : T/2 ≤ v k := le_max_left _ _
  have hv' : Tendsto v atTop (𝓝 T) := by
    simpa only [max_eq_right (half_lt_self ht).le] using
      (tendsto_const_nhds (x := T/2)).max hlu
  choose r hr using fun k => normalize hB hp (hd k)
    (hmin _ ((half_pos ht).trans_le (hd k)) (hv k))
  have hcomp : IsCompact {q : ℕ → ℝ | ∀ n, q n ∈ Icc (-B n) (B n)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨q, hq, f, hmono, hlim⟩ := hcomp.tendsto_subseq
    (x := r) fun k n => abs_le.mp ((hr k).bd n)
  exact ⟨q, v ∘ f, r ∘ f, ht, fun _ => hd _, fun _ => hv _, hv'.comp hmono.tendsto_atTop,
    hB, fun _ => hr _, tendsto_pi_nhds.mp hlim, fun n => abs_le.mpr (hq n)⟩

end Sep
end HeatBoundary
