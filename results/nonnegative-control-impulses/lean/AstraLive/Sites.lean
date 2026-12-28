import AstraLive.SteadyBase

noncomputable section
namespace NonnegativeControl
open Real

theorem rho_pos : 0 < rho := by
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem rho_lt : rho < 1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem gap_pos : 0 < 1 - rho := sub_pos.mpr rho_lt

theorem horizon_ge (N : ℕ) : 3 < horizon N := by
  unfold horizon
  nlinarith [Real.pi_gt_three, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) Real.pi_pos.le]

theorem factor_gt (N : ℕ) : 1 < rho * Real.exp (horizon N) := by
  have h : (1.5 : ℝ) < horizon N / 2 := by linarith [horizon_ge N]
  have h1 : 2.5 < Real.exp (horizon N / 2) := by
    linarith [Real.add_one_le_exp (horizon N / 2)]
  have h2 : 0.16 < rho := by
    unfold rho
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h3 : 6.25 < Real.exp (horizon N) := by
    rw [show horizon N = horizon N / 2 + horizon N / 2 by ring, Real.exp_add]
    nlinarith
  nlinarith

variable {N : ℕ}

theorem site_inj : Function.Injective (@site N) := by
  intro a b h
  unfold site at h
  have h' := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (add_left_cancel h)
  exact Fin.ext (Nat.cast_injective h')

theorem site_in (k : Fin (N+1)) : site k ∈ Set.Ioo 0 (horizon N) := by
  unfold site horizon
  constructor
  · positivity
  have h : (k.val : ℝ) ≤ N := by exact_mod_cast (show k.val ≤ N by omega)
  nlinarith [Real.pi_pos]

theorem site_lift {s : ℝ} (hs : s ∈ Set.Icc 0 (horizon N))
    (h : Real.cos (s - Real.pi / 4) = 1) : ∃ k : Fin (N+1), s = site k := by
  obtain ⟨m,hm⟩ := (Real.cos_eq_one_iff _).mp h
  have hlo : (0 : ℤ) ≤ m := by
    by_contra! hm'
    have hh : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    nlinarith [Real.pi_pos,hs.1]
  have hhi : m ≤ N := by
    by_contra! hm'
    have hh : (N : ℝ) + 1 ≤ m := by exact_mod_cast (show (N : ℤ)+1 ≤ m by omega)
    have ht := hs.2
    unfold horizon at ht
    nlinarith [Real.pi_pos]
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  have hnat : (m.toNat : ℝ) = m := by exact_mod_cast (Int.toNat_of_nonneg hlo)
  simp only [site,hnat]
  linarith

end NonnegativeControl
