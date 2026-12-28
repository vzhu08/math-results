import AstraLive.Common
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier


def Fast (S h : ℝ → ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧ τ < 1 ∧
    ∀ᶠ R in atTop, S (d * h R) ≤ C * R ^ τ

lemma inverse_mono {S h : ℝ → ℝ}
    (hm : StrictMonoOn S (Ici 0)) (hi : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x ∧ S (h x) = x) :
    MonotoneOn h (Ici 0) := by
  intro x hx y hy hxy
  exact (hm.le_iff_le (hi x hx).1 (hi y hy).1).mp (by
    rw [(hi x hx).2, (hi y hy).2]
    exact hxy)

lemma inverse_top {S h : ℝ → ℝ}
    (hm : StrictMonoOn S (Ici 0)) (hi : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x ∧ S (h x) = x) :
    Tendsto h atTop atTop := by
  refine tendsto_atTop.2 fun y => ?_
  filter_upwards [eventually_ge_atTop (S (max y 0)), eventually_ge_atTop 0] with x hxy hx
  exact (le_max_left y 0).trans ((hm.le_iff_le (mem_Ici.mpr (le_max_right y 0))
    (hi x hx).1).mp (by rw [(hi x hx).2]; exact hxy))

/-- Only a coarse polynomial bound is needed for summability. -/
theorem inverse_growth {S h : ℝ → ℝ}
    (hm : StrictMonoOn S (Ici 0)) (hi : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x ∧ S (h x) = x)
    (hf : Fast S h) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x → h x ≤ K * max 1 x := by
  obtain ⟨C,τ,hC,_,ht,he⟩ := hf (1/2) (by norm_num) (by norm_num)
  have ht' := tendsto_rpow_atTop (sub_pos.mpr ht)
  obtain ⟨P,hP⟩ := eventually_atTop.1
    (he.and ((ht'.eventually (eventually_ge_atTop (2*C))).and (eventually_ge_atTop 2)))
  have hP0 : 2 ≤ P := (hP _ le_rfl).2.2
  have step {x : ℝ} (hx : P ≤ x) : h x ≤ 2 * h (x/2) := by
    have hx0 : 0 < x := by linarith
    have rpow : x ^ (1-τ) * x ^ τ = x := by
      rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    have h0 := (hi _ hx0.le).1
    have hv : S (1/2*h x) ≤ S (h (x/2)) := by
      rw [(hi _ (by positivity : 0 ≤ x/2)).2]
      have h' := mul_le_mul_of_nonneg_right (hP x hx).2.1 (Real.rpow_nonneg hx0.le τ)
      linarith [(hP x hx).1]
    have hl := (hm.le_iff_le (mem_Ici.mpr (show 0 ≤ 1/2*h x by positivity))
      (hi _ (by positivity : 0 ≤ x/2)).1).mp hv
    linarith
  let K := max 1 (h P)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x
  induction n generalizing x with
  | zero => simp at hn; linarith
  | succ n ih =>
    rcases le_or_gt P x with hpx|hpx
    · have hhx : x/2 < (n : ℝ) := by push_cast at hn; linarith
      specialize ih (x/2) (by positivity) hhx
      rw [max_eq_right (by linarith : 1 ≤ x/2)] at ih
      rw [max_eq_right (by linarith : 1 ≤ x)]
      linarith [step hpx]
    · have h' := inverse_mono hm hi (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hpx.le)) hpx.le
      exact h'.trans ((le_max_right 1 (h P)).trans (le_mul_of_one_le_right hK.le (le_max_left _ _)))

end AsymmetricFourier
