import AstraLive.Orbit
import AstraLive.Normalize
import Mathlib.Analysis.SpecificLimits.Basic

namespace URec.Annulus

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

theorem unit_norm (T : X →L[ℂ] X) (x : X) (hx : x ≠ 0) {K : Set ℂ}
    (hk : IsCompact K) (hn : 0 ∉ K) (h : visits K T x)
    (s : ℂ) (hs : s ∈ factors T x) : ‖s‖ = 1 := by
  obtain ⟨F,cf,hf,hom⟩ := observation x hx
  let D := (fun y => ‖F y‖) ⁻¹' Icc ((1:ℝ)/2) 2
  have hd : IsClosed D := isClosed_Icc.preimage cf.norm
  have hxD : D ∈ 𝓝 x := cf.norm.continuousAt.preimage_mem_nhds
    (Icc_mem_nhds (by norm_num [hf]) (by norm_num [hf]))
  obtain ⟨g,hg⟩ := along T x hk h hd hxD
  have visit (t) (ht : t ∈ factors T x) :
      ∃ j : Fin (g+1), ∃ a ∈ K, ‖t‖ * (‖a‖ * ‖F (T^[j.val] x)‖) ∈ Icc ((1:ℝ)/2) 2 := by
    obtain ⟨j,a,ha,he⟩ := hg (t • x) ht
    refine ⟨j,a,ha,?_⟩
    change ‖F (a • T^[j.val] (t • x))‖ ∈ Icc ((1:ℝ)/2) 2 at he
    rw [comm,hom,hom,norm_mul,norm_mul,mul_left_comm] at he
    exact he
  have nz : 0 ∉ factors T x := by
    intro ht
    obtain ⟨_,_,_,hh⟩ := visit _ ht
    norm_num at hh
  rcases lt_trichotomy ‖s‖ 1 with lo|eq|hi
  · exact (nz ((closed T x).mem_of_tendsto (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lo)
      (Eventually.of_forall (power T x s hs)))).elim
  · exact eq
  obtain ⟨_,a,ha,_⟩ := visit _ hs
  obtain ⟨c,hc,hm⟩ := hk.exists_isMinOn ⟨a,ha⟩ continuous_norm.continuousOn
  have cp : 0 < ‖c‖ := norm_pos_iff.mpr (fun hc0 => hn (hc0 ▸ hc))
  have big : ∀ᶠ n : ℕ in atTop, ∀ j : Fin (g+1), ∀ b ∈ K,
      ‖s^n‖ * (‖b‖ * ‖F (T^[j.val] x)‖) ∉ Icc ((1:ℝ)/2) 2 := by
    apply eventually_all.mpr
    intro j
    by_cases h0 : F (T^[j.val] x) = 0
    · exact Eventually.of_forall (fun n b _ => by norm_num [h0])
    have hpos := mul_pos cp (norm_pos_iff.mpr h0)
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hi).eventually
      (eventually_gt_atTop (2 / (‖c‖ * ‖F (T^[j.val] x)‖)))] with n hh
    intro b hb he
    rw [norm_pow] at he
    exact (not_le_of_gt ((div_lt_iff₀ hpos).mp hh))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show ‖c‖ ≤ ‖b‖ from hm hb) (norm_nonneg _)) (by positivity)).trans he.2)
  obtain ⟨n,hbig⟩ := big.exists
  obtain ⟨j,b,hb,hh⟩ := visit _ (power T x s hs n)
  exact (hbig j b hb hh).elim

end URec.Annulus
