import AstraLive.Walks
import AstraLive.Radii
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

noncomputable section
open scoped Classical
open Module LinearMap
namespace PortSpectrum

variable {K P : Type} [Field K] [Fintype P]

theorem peel (A : End K (P → K)) (z : K) (hz : z ≠ 0) (he : A.HasEigenvalue z) :
    ∃ B : End K (P → K), finrank K B.range < finrank K A.range ∧
      (∀ u, u ≠ 0 → B.HasEigenvalue u → A.HasEigenvalue u) ∧
      ∀ k : ℕ, 0 < k → trace K _ (A^k) = z^k + trace K _ (B^k) := by
  obtain ⟨w,hw⟩ := he.exists_hasEigenvector
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw.2
  have hi' : w i ≠ 0 := hi
  let f : (P → K) →ₗ[K] K := (w i)⁻¹ • LinearMap.proj i
  have hf : f w = 1 := inv_mul_cancel₀ hi'
  let B : End K (P → K) := A - (f.comp A).smulRight w
  have bx (x) : B x = A x - f (A x) • w := rfl
  have bw : B w = 0 := by rw [bx,hw.apply_eq_smul,map_smul, hf,smul_eq_mul,mul_one,sub_self]
  have hw' : w ∈ A.range := ⟨z⁻¹ • w,by rw [map_smul,hw.apply_eq_smul,inv_smul_smul₀ hz]⟩
  refine ⟨B,Submodule.finrank_lt_finrank_of_lt ?_,?_,?_⟩
  · constructor
    · rintro _ ⟨x,rfl⟩
      rw [bx]
      exact A.range.sub_mem (LinearMap.mem_range_self _ _) (A.range.smul_mem _ hw')
    · intro h
      obtain ⟨x,hx⟩ := h hw'
      have h0 : f (B x) = 0 := by
        rw [bx,map_sub,map_smul,hf,smul_eq_mul,mul_one,sub_self]
      rw [hx,hf] at h0
      exact one_ne_zero h0
  · intro u hu huB
    by_cases h : u = z
    · rwa [h]
    obtain ⟨y,hy⟩ := huB.exists_hasEigenvector
    have hy' : A y = u • y + f (A y) • w := sub_eq_iff_eq_add.mp hy.apply_eq_smul
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := (u-z) • y + f (A y) • w)
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
    constructor
    · rw [map_add,map_smul,map_smul,hw.apply_eq_smul]
      conv => lhs; lhs; rhs; rw [hy']
      module
    · intro heq
      have hh := congrArg B heq
      rw [map_add,map_smul,map_smul,hy.apply_eq_smul,bw,smul_zero,add_zero,map_zero] at hh
      exact (smul_ne_zero (sub_ne_zero.mpr h) (smul_ne_zero hu hy.2)) hh
  · have form (k : ℕ) :
        B^(k+1) = A^(k+1) - (f.comp (A^(k+1) : End K (P → K))).smulRight w := by
      induction k with
      | zero => simp only [zero_add, pow_one]; rfl
      | succ k ih =>
        apply LinearMap.ext
        intro x
        rw [pow_succ' B,mul_apply_eq_comp,ih]
        change B ((A^(k+1)) x - f ((A^(k+1)) x) • w) = _
        rw [map_sub,map_smul,bw,smul_zero,sub_zero,bx,pow_succ' A (k+1)]
        rfl
    rintro (_|k) hk
    · omega
    rw [form k,map_sub,trace_smulRight,LinearMap.comp_apply, hw.pow_apply,map_smul,
      hf,smul_eq_mul,mul_one,add_sub_cancel]

theorem spectral_list [IsAlgClosed K] (A : End K (P → K)) :
    ∃ s : List K, s.length ≤ finrank K A.range ∧
      (∀ z ∈ s, z ≠ 0 ∧ A.HasEigenvalue z) ∧
      ∀ k : ℕ, 0 < k → trace K _ (A^k) = (s.map fun z => z^k).sum := by
  generalize h : finrank K A.range = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hne : ∃ z : K, z ≠ 0 ∧ A.HasEigenvalue z
    · obtain ⟨z,hz,he⟩ := hne
      obtain ⟨B,hr,hsub,hstep⟩ := peel A z hz he
      obtain ⟨s,hs,hm,hp⟩ := ih _ (hr.trans_eq h) B rfl
      refine ⟨z :: s, by simp only [List.length_cons]; omega,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hh
        · exact ⟨hz,he⟩
        · exact ⟨(hm x hh).1,hsub x (hm x hh).1 (hm x hh).2⟩
      · intro k hk
        rw [List.map_cons,List.sum_cons,hstep k hk,hp k hk]
    · refine ⟨[],Nat.zero_le _,by simp,?_⟩
      intro k hk
      rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
      apply Multiset.sum_eq_zero
      intro u hu
      have hm := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hu
      rw [← Module.End.mem_spectrum_iff_isRoot_charpoly,spectrum.map_pow_of_pos _ hk] at hm
      obtain ⟨z,hz,rfl⟩ := hm
      have hz0 : z = 0 := by
        by_contra h0
        exact hne ⟨z,h0,Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz⟩
      simp only [hz0, zero_pow hk.ne']

end PortSpectrum
noncomputable section
open scoped Classical
open Fintype Module
namespace PortSpectrum

variable {V P : Type} [Fintype V] [Fintype P]

omit [Fintype V] in
theorem nb_action (v : P → V) (e : Equiv.Perm P) (x : P → ℂ) (p : P) :
    (nb v e).toLin' x p = step v e x p := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_apply]
  unfold dotProduct step
  have hsplit : (∑ a, if v a = v p then x (e a) else 0) =
      (∑ a, (if v a = v p ∧ a ≠ p then x (e a) else 0)) + x (e p) := by
    rw [show x (e p) = ∑ a : P, if a = p then x (e a) else 0 from by simp,
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a = p
    · subst a; simp
    · simp [h]
  rw [hsplit,add_sub_cancel_right]
  refine Fintype.sum_equiv e.symm _ _ fun y => ?_
  simp [Matrix.row,nb,ite_mul]

omit [Fintype V] in
private theorem lift_ev (v : P → V) (e : Equiv.Perm P) (t : ℝ)
    (x : P → ℝ) (hx : x ≠ 0) (h : ∀ p, step v e x p = t*x p) :
    Module.End.HasEigenvalue (nb v e).toLin' (t : ℂ) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun i => (x i : ℂ))
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · funext p
    rw [nb_action, Pi.smul_apply,smul_eq_mul]
    have he := congrArg Complex.ofReal (h p)
    unfold step at he ⊢
    simpa only [Complex.ofReal_sub,Complex.ofReal_sum,apply_ite Complex.ofReal,
      Complex.ofReal_mul,Complex.ofReal_zero] using he
  · intro he
    refine hx (funext fun i => Complex.ofReal_injective ?_)
    exact congrFun he i

private theorem tr_eq (M : Matrix P P ℂ) (k : ℕ) :
    LinearMap.trace ℂ _ (M.toLin' ^ k) = (M ^ k).trace := by
  rw [← Matrix.toLin'_pow,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ P)]
  change (LinearMap.toMatrix' ((M ^ k).toLin')).trace = _
  exact congrArg Matrix.trace (LinearMap.toMatrix'.apply_symm_apply _)
theorem pair_term (z : ℂ) (q c : ℝ) (k : ℕ) (hq : 0 ≤ q)
    (hc : 0 ≤ c) (hcq : c * q ≤ 1)
    (hz : ‖z‖ ≤ q) (hi : z.im ≠ 0 → ‖z‖^2 ≤ q) :
    -(2 * q^k) ≤ (z^(2*k)).re + c * (z^(2*k+1)).re := by
  have hRe (w : ℂ) : -‖w‖ ≤ w.re :=
    (abs_le.mp (Complex.abs_re_le_norm w)).1
  have hcz : c * ‖z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hz hc).trans hcq
  by_cases him : z.im = 0
  · have he : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have hf : 0 ≤ 1 + c * z.re := by
      linarith only [hcz, mul_le_mul_of_nonneg_left (hRe z) hc]
    rw [← he]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [pow_succ, pow_mul]
    calc
      -(2 * q^k) ≤ 0 := by linarith only [pow_nonneg hq k]
      _ ≤ (z.re ^ 2)^k * (1 + c * z.re) :=
        mul_nonneg (pow_nonneg (sq_nonneg z.re) k) hf
      _ = _ := by ring
  · have hev : ‖z^(2*k)‖ ≤ q^k := by
      rw [norm_pow, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hi him) k
    have hodd : c * ‖z^(2*k+1)‖ ≤ q^k := by
      rw [pow_succ, norm_mul, mul_left_comm c]
      exact (mul_le_of_le_one_right (norm_nonneg _) hcz).trans hev
    linarith only [hev, hodd, hRe (z^(2*k)),
      mul_le_mul_of_nonneg_left (hRe (z^(2*k+1))) hc]

theorem trace_pair (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (a q c : ℝ) (ha : 1 < a) (hn : 0 < card V)
    (havg : (a+1) * card V ≤ (card P : ℝ)) (hq : 0 ≤ q)
    (hd : ∀ i, (degree v i : ℝ) ≤ q + 1) (hc : 0 ≤ c) (hcq : c * q ≤ 1)
    (k : ℕ) (hk : 0 < k) :
    a^(2*k) + c * a^(2*k+1) - card P * (2*q^k) ≤
      ((nb v e ^ (2*k)).trace).re + c * ((nb v e ^ (2*k+1)).trace).re := by
  let A : End ℂ (P → ℂ) := (nb v e).toLin'
  obtain ⟨t,ht,x,hx,h⟩ := principal v e he a ha hn havg
  have ht' : 0 < t := by linarith
  obtain ⟨B,hr,hev,hpow⟩ := peel A t (Complex.ofReal_ne_zero.mpr ht'.ne')
    (lift_ev v e t x hx h)
  obtain ⟨s,hs,hspec,htr⟩ := spectral_list B
  have count : s.length ≤ card P := by
    rw [← Module.finrank_pi ℂ]
    exact hs.trans (hr.le.trans (Submodule.finrank_le _))
  have lower (z : ℂ) (hz : z ∈ s) :
      -(2 * q^k) ≤ (z^(2*k)).re + c * (z^(2*k+1)).re := by
    obtain ⟨hne,hzB⟩ := hspec z hz
    obtain ⟨y,hy⟩ := (hev z hne hzB).exists_hasEigenvector
    have hstep (p) : step v e y p = z * y p := by
      rw [← nb_action]
      exact congrFun hy.apply_eq_smul p
    exact pair_term z q c k hq hc hcq (modulus v e q hq hd z y hy.2 hstep)
      (fun hi => nonreal v e he q hd z hi y hy.2 hstep)
  have ls (l : List ℂ) (hl : ∀ z ∈ l, z ∈ s) :
      -(l.length * (2*q^k)) ≤ ((l.map fun z => z^(2*k)).sum).re +
        c * ((l.map fun z => z^(2*k+1)).sum).re := by
    induction l with
    | nil => simp
    | cons y l ih =>
      have hp := lower y (hl y (by simp))
      have htail := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons, Complex.add_re,List.length_cons,
        Nat.cast_add, Nat.cast_one]
      linarith only [hp,htail]
  have val (j : ℕ) (hj : 0 < j) : ((nb v e ^ j).trace).re =
      t^j + ((s.map fun z => z^j).sum).re := by
    rw [← tr_eq]
    change (LinearMap.trace ℂ _ (A ^ j)).re = _
    rw [hpow j hj, htr j hj, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [val (2*k) (by omega),val (2*k+1) (by omega)]
  have ha0 := show 0 ≤ a by linarith
  have hcount := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr count)
    (show 0 ≤ 2 * q^k by positivity)
  linarith only [hcount,ls s (fun _ h' => h'),pow_le_pow_left₀ ha0 ht (2*k),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ht (2*k+1)) hc]

end PortSpectrum
