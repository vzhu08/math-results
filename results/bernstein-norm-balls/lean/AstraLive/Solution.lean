import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

theorem BaranSroka.circle_bound
    (n : ℕ) (hn : 0 < n) (F : Polynomial ℂ) (hF : F.natDegree ≤ 2 * n)
    (b M : ℝ) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = 1 → b * ‖F.eval z‖ ≤ M) :
    b * ‖F.derivative.eval 1 - (n : ℂ) * F.eval 1‖ ≤ (n : ℝ) * M := by
  let m : ℕ := 2 * n
  have hm : 0 < m := by unfold m; omega
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let a := Complex.exp (2 * ↑Real.pi * Complex.I / ((2 * m : ℕ) : ℂ))
  have ha : IsPrimitiveRoot a (2 * m) := Complex.isPrimitiveRoot_exp _ (by omega)
  have ha2 : a ^ m = -1 := by
    have hsq : (a ^ m) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm]; exact ha.pow_eq_one
    exact (sq_eq_one_iff.mp hsq).resolve_left (ha.pow_ne_one_of_pos_of_lt hm.ne' (by omega))
  let ζ := a ^ 2
  have hζ : IsPrimitiveRoot ζ m := ha.pow (by omega) rfl
  have hz1 : ζ ^ m = 1 := hζ.pow_eq_one
  have hz2 : ∀ k : ℕ, 0 < k → k < m → ζ ^ k ≠ 1 :=
    fun _ hk hkm => hζ.pow_ne_one_of_pos_of_lt hk.ne' hkm
  let z := fun j : ℕ => a * ζ ^ j
  have hz : ∀ j, (z j) ^ m = -1 := by
    intro j
    dsimp [z]
    rw [mul_pow, ha2, pow_right_comm, hz1, one_pow, mul_one]
  have zn : ∀ j, ‖z j‖ = 1 := by
    intro j
    apply Complex.norm_eq_one_of_pow_eq_one (n := m * 2) _ (by omega)
    rw [pow_mul, hz]; norm_num
  have orth : ∀ k : ℕ, 0 < k → k < m → ∑ j ∈ Finset.range m, z j ^ k = 0 := by
    intro k hk hkm
    have g : ∑ j ∈ Finset.range m, (ζ ^ k) ^ j = 0 := by
      apply (mul_eq_zero.mp ((_root_.geom_sum_mul (ζ ^ k) m).trans (by
        rw [pow_right_comm, hz1, one_pow, sub_self]))).resolve_right
      exact sub_ne_zero.mpr (hz2 k hk hkm)
    simp only [z, mul_pow, pow_right_comm ζ _ k, ← Finset.mul_sum, g, mul_zero]
  let T := fun j : ℕ => ∑ i ∈ Finset.range m, z j ^ i
  have Tm : ∀ j, (1 - z j) * T j = 2 := by
    intro j
    dsimp [T]
    linear_combination -(geom_sum_mul (z j) m) - hz j
  have Ts : ∑ j ∈ Finset.range m, T j = (m : ℂ) := by
    dsimp [T]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
    · simp
    · exact fun k hk hk0 => orth k (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk)
  let U := fun j : ℕ => starRingEnd ℂ (T j)
  have Um : ∀ j, (z j - 1) * U j = 2 * z j := by
    intro j
    have h1 := congrArg (starRingEnd ℂ) (Tm j)
    simp only [map_mul, map_sub, map_one, map_ofNat] at h1
    have h2 : z j * starRingEnd ℂ (z j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, zn]; norm_num
    dsimp [U]
    linear_combination z j * h1 + (starRingEnd ℂ (T j)) * h2
  have Us : ∀ k : ℕ, k < m → (∑ j ∈ Finset.range m, U j * z j ^ k) = (m : ℂ) := by
    intro k hk
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, U, ← map_sum, Ts, map_natCast]
    | succ k ih =>
      have H : ∀ j : ℕ, U j * z j ^ (k+1) = U j * z j ^ k + 2 * z j ^ (k+1) := by
        intro j
        rw [pow_succ]
        linear_combination z j ^ k * Um j
      simp_rw [H]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, orth (k+1) (by omega) hk, ih (by omega)]
      ring
  let W := fun j : ℕ => ‖T j‖ ^ 2
  have Wc : ∀ j : ℕ, (W j : ℂ) = T j * U j := by
    intro j
    dsimp [W, U]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let D := fun k : ℕ => ∑ j ∈ Finset.range m, (W j : ℂ) * z j ^ k
  have Dk : ∀ k, k ≤ m → D k = D 0 - 2 * m * k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have H : D k - D (k+1) = 2 * m := by
        rw [← Us k hk]
        dsimp [D]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Wc, pow_succ]
        linear_combination (U j * z j ^ k) * Tm j
      push_cast
      linear_combination ih (by omega) - H
  have D0 : D 0 = (m : ℂ) ^ 2 := by
    have H : D m = -D 0 := by
      dsimp [D]
      simp only [hz, pow_zero, mul_neg, mul_one, Finset.sum_neg_distrib]
    linear_combination (H - Dk m le_rfl) / 2
  have Wsum : ∑ j ∈ Finset.range m, W j = (m : ℝ)^2 := by
    dsimp [D] at D0
    simp only [pow_zero, mul_one] at D0
    exact_mod_cast D0
  change ∀ z : ℂ, ‖z‖ = 1 → b * ‖Polynomial.aeval z F‖ ≤ M at h
  change b * ‖Polynomial.aeval (1:ℂ) F.derivative - (n:ℂ) * Polynomial.aeval (1:ℂ) F‖ ≤ (n:ℝ) * M
  have comb : (∑ j ∈ Finset.range m, (W j : ℂ) * Polynomial.aeval (z j) F) =
      -(2 * (m : ℂ)) * (Polynomial.aeval (1:ℂ) F.derivative - (n : ℂ) * Polynomial.aeval (1:ℂ) F) := by
    have deg : F.natDegree < m + 1 := Nat.lt_succ_of_le hF
    rw [F.as_sum_range_C_mul_X_pow' deg]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have d := Dk k hk'
    rw [D0] at d
    have mn : (m : ℂ) = 2 * n := by dsimp [m]; push_cast; ring
    have ame : ∀ x : ℂ, algebraMap ℂ ℂ x = x := fun _ => rfl
    simp only [Polynomial.derivative_C_mul_X_pow, map_mul,
      Polynomial.aeval_C, map_pow, Polynomial.aeval_X, one_pow, mul_one, ame]
    have e : ∑ j ∈ Finset.range m, (W j : ℂ) * (F.coeff k * z j ^ k) = F.coeff k * D k := by
      dsimp [D]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [e,d,mn]
    push_cast
    ring
  have Wpos : ∀ j, 0 ≤ W j := fun j => sq_nonneg _
  have bound : b * ‖∑ j ∈ Finset.range m, (W j : ℂ) * Polynomial.aeval (z j) F‖ ≤ (m : ℝ)^2 * M := by
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hb) ?_
    rw [Finset.mul_sum, ← Wsum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Wpos j), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h (z j) (zn j)) (Wpos j)
  rw [comb, norm_mul, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_ofNat] at bound
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (m : ℝ) by positivity)
  calc
    _ = b * (2 * (m : ℝ) * ‖Polynomial.aeval (1:ℂ) F.derivative - (n : ℂ) * Polynomial.aeval (1:ℂ) F‖) := by ring
    _ ≤ (m : ℝ)^2 * M := bound
    _ = _ := by dsimp [m]; push_cast; ring

set_option maxHeartbeats 1400000 in
theorem BaranSroka.circle_lift
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (n : ℕ)
    (c : Fin m → ℂ) (a : Fin m → ℕ → ℂ) (L : Fin m → ℕ → E →ₗ[ℝ] ℂ)
    (x v : E) (d : ℝ) :
    let P : E → ℂ := fun y => ∑ i, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)
    ∃ F : Polynomial ℂ, F.natDegree ≤ 2 * n ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        F.eval z = z ^ n * P (z.re • x + (z.im * d) • v)) ∧
      (d : ℂ) * deriv (fun t : ℝ => P (x + t • v)) 0 =
        Complex.I * (F.derivative.eval 1 - (n : ℂ) * F.eval 1) := by
  dsimp only
  simp only [← Polynomial.coe_aeval_eq_eval]
  let Good (r : ℕ) (f : E → ℂ) : Prop :=
    ∃ (F : Polynomial ℂ) (b : ℂ), F.natDegree ≤ 2 * r ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        Polynomial.aeval z F = z ^ r * f (z.re • x + (z.im * d) • v)) ∧
      HasDerivAt (fun t : ℝ => f (x + t • v)) b 0 ∧
      (d : ℂ) * b = Complex.I * (Polynomial.aeval (1 : ℂ) F.derivative - (r : ℂ) * Polynomial.aeval (1 : ℂ) F)
  have hline (u : ℂ) (T : E →ₗ[ℝ] ℂ) : Good 1 (fun y => u + T y) := by
    let A := (T x - Complex.I * (d : ℂ) * T v) / 2
    let B := (T x + Complex.I * (d : ℂ) * T v) / 2
    let F : Polynomial ℂ :=
      (Polynomial.C A * Polynomial.X + Polynomial.C u) * Polynomial.X + Polynomial.C B
    refine ⟨F, T v, ?_, ?_, ?_, ?_⟩
    · have hdeg : (Polynomial.C A * Polynomial.X + Polynomial.C u).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
        exact Polynomial.natDegree_mul_le.trans (by simp)
      dsimp only [F]
      refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]
      omega
    · intro z hz
      have hp : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      have hm : z * ((z.re : ℂ) - (z.im : ℂ) * Complex.I) = 1 := by
        have hs : z.re * z.re + z.im * z.im = 1 := by
          simpa only [Complex.normSq_apply, hz, one_pow] using Complex.normSq_eq_norm_sq z
        apply Complex.ext <;> simp <;> nlinarith only [hs]
      simp only [F, A, B, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self_apply, pow_one, map_smul, Complex.real_smul, Complex.ofReal_mul]
      linear_combination
        ((T x - Complex.I * (d : ℂ) * T v) / 2 * z) * hp -
        ((T x + Complex.I * (d : ℂ) * T v) / 2) * hm -
        ((d : ℂ) * T v * z * (z.im : ℂ)) * Complex.I_sq
    · simpa only [map_add, map_smul, add_assoc, one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (T v)).const_add (u + T x))
    · simp [F, A, B, Polynomial.derivative_mul]
      linear_combination ((d : ℂ) * T v) * Complex.I_sq
  have hmul (r : ℕ) (f g : E → ℂ) (hf : Good r f) (hg : Good 1 g) :
      Good (r + 1) (fun y => f y * g y) := by
    obtain ⟨F, b, hF, eF, dF, tF⟩ := hf
    obtain ⟨G, b', hG, eG, dG, tG⟩ := hg
    refine ⟨F * G, b * g x + f x * b', ?_, ?_, ?_, ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      omega
    · intro z hz
      rw [map_mul, eF z hz, eG z hz, pow_succ z r, pow_one]
      ring
    · simpa only [zero_smul, add_zero] using dF.fun_mul dG
    · have f1 : Polynomial.aeval (1 : ℂ) F = f x := by simpa only [Complex.one_re, Complex.one_im, zero_mul, one_smul, zero_smul, add_zero, one_pow, one_mul] using eF 1 (by simp)
      have g1 : Polynomial.aeval (1 : ℂ) G = g x := by simpa only [Complex.one_re, Complex.one_im, zero_mul, one_smul, zero_smul, add_zero, one_pow, one_mul] using eG 1 (by simp)
      simp only [Polynomial.derivative_mul, map_add, map_mul,
        Nat.cast_add, Nat.cast_one, f1, g1] at tF tG ⊢
      linear_combination g x * tF + f x * tG
  have hterm (i : Fin m) (r : ℕ) :
      Good r (fun y => c i * ∏ j ∈ Finset.range r, (a i j + L i j y)) := by
    induction r with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, mul_one]
      refine ⟨Polynomial.C (c i), 0, ?_, ?_, hasDerivAt_const (0 : ℝ) (c i), ?_⟩ <;> simp
    | succ r ih =>
      simp only [Finset.prod_range_succ, ← mul_assoc]
      exact hmul r (fun y => c i * ∏ j ∈ Finset.range r, (a i j + L i j y)) (fun y => a i r + L i r y) ih (hline (a i r) (L i r))
  have hadd (f g : E → ℂ) (hf : Good n f) (hg : Good n g) :
      Good n (fun y => f y + g y) := by
    obtain ⟨F, b, hF, eF, dF, tF⟩ := hf
    obtain ⟨G, b', hG, eG, dG, tG⟩ := hg
    refine ⟨F + G, b + b', (Polynomial.natDegree_add_le ..).trans (max_le hF hG), ?_,
      dF.add dG, ?_⟩
    · intro z hz
      rw [map_add, eF z hz, eG z hz, mul_add]
    · simp only [map_add]
      linear_combination tF + tG
  have hsum (s : Finset (Fin m)) :
      Good n (fun y => ∑ i ∈ s, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine ⟨0, 0, ?_, ?_, hasDerivAt_const (0 : ℝ) (0 : ℂ), ?_⟩ <;> simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact hadd (fun y => c i * ∏ j ∈ Finset.range n, (a i j + L i j y)) (fun y => ∑ i ∈ s, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)) (hterm i n) ih
  obtain ⟨F, b, hF, eF, dF, tF⟩ := hsum Finset.univ
  refine ⟨F, hF, eF, ?_⟩
  rw [dF.deriv]
  exact tF

set_option maxHeartbeats 700000 in
theorem BaranSroka.transfer
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k)
    (fourier : ∀ (n : ℕ) (hn : 0 < n) (F : Polynomial ℂ) (hF : F.natDegree ≤ 2 * n)
    (b M : ℝ) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (h : ∀ z : ℂ, ‖z‖ = 1 → b * ‖F.eval z‖ ≤ M),
    b * ‖F.derivative.eval 1 - (n : ℂ) * F.eval 1‖ ≤ (n : ℝ) * M)
    (lift : ∀ {m : ℕ} (n : ℕ)
    (c : Fin m → ℂ) (a : Fin m → ℕ → ℂ) (L : Fin m → ℕ → E →ₗ[ℝ] ℂ)
    (x v : E) (d : ℝ),
    let P : E → ℂ := fun y => ∑ i, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)
    ∃ F : Polynomial ℂ, F.natDegree ≤ 2 * n ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        F.eval z = z ^ n * P (z.re • x + (z.im * d) • v)) ∧
      (d : ℂ) * deriv (fun t : ℝ => P (x + t • v)) 0 =
        Complex.I * (F.derivative.eval 1 - (n : ℂ) * F.eval 1)) :
    let s := (Real.sqrt (k : ℝ))⁻¹
    let A := s * Real.sqrt (1 - s ^ 2) ^ (k - 1)
    0 < A ∧
    IsGreatest ((fun r : ℝ => r * Real.sqrt (1 - r ^ 2) ^ (k - 1)) '' Set.Icc 0 1) A ∧
    (∀ n m : ℕ, ∀ (c : Fin m → ℂ) (a : Fin m → ℕ → ℂ) (L : Fin m → ℕ → E →ₗ[ℝ] ℂ),
      let P : E → ℂ := fun y => ∑ i, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)
      let w : E → ℝ := fun y => Real.sqrt (1 - ‖y‖ ^ 2)
      ∀ (M : ℝ), 0 ≤ M → (∀ y : E, ‖y‖ ≤ 1 → w y ^ (k - 1) * ‖P y‖ ≤ M) →
      ∀ x v : E, ‖x‖ ≤ 1 →
        w x ^ k * ‖deriv (fun t : ℝ => P (x + t • v)) 0‖ ≤
          A⁻¹ * ((n : ℝ) * ‖v‖ * M)) := by
  have free {n m : ℕ}
    (c : Fin m → ℂ) (a : Fin m → ℕ → ℂ) (L : Fin m → ℕ → E →ₗ[ℝ] ℂ)
    {M : ℝ} (hM : 0 ≤ M) (x v : E) (hx : ‖x‖ ≤ 1)
    (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) :
    let P : E → ℂ := fun y => ∑ i, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)
    let w : E → ℝ := fun y => Real.sqrt (1 - ‖y‖ ^ 2)
    (∀ y : E, ‖y‖ ≤ 1 → w y ^ (k - 1) * ‖P y‖ ≤ M) →
      s * Real.sqrt (1 - s ^ 2) ^ (k - 1) * w x ^ k *
        ‖deriv (fun t : ℝ => P (x + t • v)) 0‖ ≤ (n : ℝ) * ‖v‖ * M := by
    intro P w hP
    by_cases hn : n = 0
    · subst n
      simp [P]
    by_cases hv : v = 0
    · subst v
      simp
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have wx : 0 ≤ w x := Real.sqrt_nonneg _
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have wsq : w x ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx2)
    let t := Real.sqrt (1 - s ^ 2)
    have ht : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith only [hs, hs1])
    let d := s * w x / ‖v‖
    have hd : 0 ≤ d := div_nonneg (mul_nonneg hs.le wx) hvp.le
    have hdv : d * ‖v‖ = s * w x := div_mul_cancel₀ _ hvp.ne'
    let b := (t * w x) ^ (k - 1)
    have hb : 0 ≤ b := pow_nonneg (mul_nonneg ht wx) _
    obtain ⟨F, hdeg, hval, hder⟩ := lift n c a L x v d
    have hall : ∀ z : ℂ, ‖z‖ = 1 → b * ‖Polynomial.aeval z F‖ ≤ M := by
      intro z hz
      let u := z.re • x + (z.im * d) • v
      have htri : ‖u‖ ≤ |z.re| * ‖x‖ + |z.im| * (s * w x) := by
        refine (norm_add_le (z.re • x) ((z.im * d) • v)).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hd, mul_assoc |z.im| d, hdv]
      have hu : |z.re| ^ 2 + |z.im| ^ 2 = 1 := by
        have hnorm := Complex.normSq_eq_norm_sq z
        rw [Complex.normSq_apply, hz, one_pow] at hnorm
        rw [sq_abs, sq_abs, sq, sq]
        exact hnorm
      have hcs : (|z.re| * ‖x‖ + |z.im| * (s * w x)) ^ 2 ≤
          ‖x‖ ^ 2 + (s * w x) ^ 2 := by
        calc
          _ ≤ (|z.re| ^ 2 + |z.im| ^ 2) * (‖x‖ ^ 2 + (s * w x) ^ 2) := by
            nlinarith only [sq_nonneg (|z.re| * (s * w x) - |z.im| * ‖x‖)]
          _ = _ := by rw [hu, one_mul]
      have hdist : (t * w x) ^ 2 ≤ 1 - ‖u‖ ^ 2 := by
        have h := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
        rw [mul_pow, wsq] at h
        rw [mul_pow, ht2, wsq]
        linarith only [h]
      have hu1 : ‖u‖ ≤ 1 := by nlinarith [sq_nonneg (t * w x)]
      have hwu : t * w x ≤ w u := by
        exact (Real.le_sqrt (mul_nonneg ht wx) (by nlinarith [norm_nonneg u])).mpr hdist
      have hpow : b ≤ w u ^ (k - 1) := pow_le_pow_left₀ (mul_nonneg ht wx) hwu _
      have hev : Polynomial.aeval z F = z ^ n * P u := hval z hz
      rw [hev, norm_mul, norm_pow, hz, one_pow, one_mul]
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (hP u hu1)
    have h := fourier n (Nat.pos_of_ne_zero hn) F hdeg b M hb hM hall
    have hD : d * ‖deriv (fun r : ℝ => P (x + r • v)) 0‖ =
        ‖Polynomial.aeval (1 : ℂ) F.derivative - (n : ℂ) * Polynomial.aeval (1 : ℂ) F‖ := by
      have hh := congrArg (fun z : ℂ => ‖z‖) hder
      dsimp only at hh
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd,
        norm_mul, Complex.norm_I, one_mul] at hh
      exact hh
    change b * ‖Polynomial.aeval (1 : ℂ) F.derivative -
      (n : ℂ) * Polynomial.aeval (1 : ℂ) F‖ ≤ (n : ℝ) * M at h
    rw [← hD] at h
    calc
      _ = (b * (d * ‖deriv (fun r : ℝ => P (x + r • v)) 0‖)) * ‖v‖ := by
        change s * t ^ (k - 1) * w x ^ k * _ = _
        have hwk : w x ^ k = w x ^ (k - 1) * w x := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        dsimp only [b]
        rw [hwk, mul_pow]
        linear_combination - (t ^ (k - 1) * w x ^ (k - 1) *
          ‖deriv (fun r : ℝ => P (x + r • v)) 0‖) * hdv
      _ ≤ (n : ℝ) * M * ‖v‖ := mul_le_mul_of_nonneg_right h hvp.le
      _ = _ := by ring
  intro s A
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 1 ≤ Real.sqrt (k : ℝ) := by
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hk')
  have hs : 0 < s := inv_pos.mpr (by linarith : 0 < Real.sqrt (k : ℝ))
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hsk
  have hs2 : s ^ 2 = (k : ℝ)⁻¹ := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hA : 0 < A := by
    by_cases h : k = 1
    · simpa [A, h] using hs
    have hk2 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hpos : 0 < 1 - s ^ 2 := by
      rw [hs2]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hk2)
    exact mul_pos hs (pow_pos (Real.sqrt_pos.2 hpos) _)
  refine ⟨hA, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨⟨s, ⟨hs.le, hs1⟩, rfl⟩, ?_⟩
    rintro _ ⟨r, ⟨hr, hr1⟩, rfl⟩
    dsimp only
    by_cases hk1 : k = 1
    · simpa [A, s, hk1] using hr1
    have hka : 1 < k := by omega
    have hkr : (1 : ℝ) < k := by exact_mod_cast hka
    have hrel : (k : ℝ) * s ^ 2 = 1 := by
      rw [hs2, mul_inv_cancel₀ (by linarith)]
    have hsr : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs, hs1]
    have hrr : 0 ≤ 1 - r ^ 2 := by nlinarith only [hr, hr1]
    rcases hrr.eq_or_lt with hz|hpos
    · rw [← hz, Real.sqrt_zero, zero_pow (by omega : k - 1 ≠ 0), mul_zero]
      exact hA.le
    let u := (1 - s ^ 2) / (1 - r ^ 2)
    have hu : 0 ≤ u := div_nonneg hsr hpos.le
    have hstep : (k : ℝ) * r ^ 2 ≤ 1 + ((k - 1 : ℕ) : ℝ) * (u - 1) := by
      apply le_of_mul_le_mul_right _ hpos
      have he : (1 + ((k - 1 : ℕ) : ℝ) * (u - 1)) * (1 - r ^ 2) -
          (k : ℝ) * r ^ 2 * (1 - r ^ 2) = (k : ℝ) * (r ^ 2 - s ^ 2)^2 := by
        dsimp only [u]
        rw [Nat.cast_sub hk, Nat.cast_one, add_mul, one_mul, mul_assoc,
          sub_mul ((1 - s ^ 2) / (1 - r ^ 2)) 1, div_mul_cancel₀ _ hpos.ne']
        linear_combination (2 * r ^ 2 - s ^ 2 - 1) * hrel
      exact sub_nonneg.mp (he.symm ▸ (by positivity : (0 : ℝ) ≤ (k : ℝ) * (r ^ 2 - s ^ 2)^2))
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ u - 1 by linarith) (k - 1)
    rw [show 1 + (u - 1) = u by ring] at hpow
    have hupp := hstep.trans hpow
    dsimp only [u] at hupp
    rw [div_pow] at hupp
    have hm := (le_div_iff₀ (pow_pos hpos (k - 1))).mp hupp
    have hf : r ^ 2 * (1 - r ^ 2) ^ (k - 1) ≤ s ^ 2 * (1 - s ^ 2) ^ (k - 1) := by
      calc
        _ = ((k : ℝ) * s ^ 2) * (r ^ 2 * (1 - r ^ 2) ^ (k - 1)) := by rw [hrel, one_mul]
        _ = s ^ 2 * ((k : ℝ) * r ^ 2 * (1 - r ^ 2) ^ (k - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    have hrepr (x : ℝ) (h : 0 ≤ 1 - x ^ 2) :
        (x * Real.sqrt (1 - x ^ 2) ^ (k - 1)) ^ 2 = x ^ 2 * (1 - x ^ 2) ^ (k - 1) := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt h]
    have hsq : (r * Real.sqrt (1 - r ^ 2) ^ (k - 1)) ^ 2 ≤ A ^ 2 := by
      dsimp only [A]
      rw [hrepr r hrr, hrepr s hsr]
      exact hf
    exact le_of_sq_le_sq hsq hA.le
  · intro n m c a L P w M hM hP x v hx
    have h := free (n := n) c a L hM x v hx s hs hs1 hP
    apply (le_inv_mul_iff₀ hA).mpr
    rw [← mul_assoc]
    exact h

theorem BaranSroka.norm_ball_sharp
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) :
    let s := (Real.sqrt (k : ℝ))⁻¹
    let A := s * Real.sqrt (1 - s ^ 2) ^ (k - 1)
    0 < A ∧
    IsGreatest ((fun r : ℝ => r * Real.sqrt (1 - r ^ 2) ^ (k - 1)) '' Set.Icc 0 1) A ∧
    (∀ n m : ℕ, ∀ (c : Fin m → ℂ) (a : Fin m → ℕ → ℂ) (L : Fin m → ℕ → E →ₗ[ℝ] ℂ),
      let P : E → ℂ := fun y => ∑ i, c i * ∏ j ∈ Finset.range n, (a i j + L i j y)
      let w : E → ℝ := fun y => Real.sqrt (1 - ‖y‖ ^ 2)
      ∀ (M : ℝ), 0 ≤ M → (∀ y : E, ‖y‖ ≤ 1 → w y ^ (k - 1) * ‖P y‖ ≤ M) →
      ∀ x v : E, ‖x‖ ≤ 1 →
        w x ^ k * ‖deriv (fun t : ℝ => P (x + t • v)) 0‖ ≤
          A⁻¹ * ((n : ℝ) * ‖v‖ * M)) := by
  exact BaranSroka.transfer (E := E) hk BaranSroka.circle_bound
    (fun {m} n c a L x v d => BaranSroka.circle_lift n c a L x v d)
