import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.NumberTheory.Divisors


namespace SpectralGeometry.RayBound

/-- A geometric sum, estimated uniformly at its last index. -/
lemma geom {a : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, Real.exp (n * a)) ≤
      D * Real.exp (N * a) := by
  have he : 0 < Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  let D := Real.exp a / (Real.exp a - 1)
  have hD : 0 < D := div_pos (Real.exp_pos _) he
  have hstep : D + Real.exp a = D * Real.exp a := by
    have : D * (Real.exp a - 1) = Real.exp a := div_mul_cancel₀ _ he.ne'
    linarith
  refine ⟨D,hD,?_⟩
  intro N
  induction N with
  | zero => simpa using hD.le
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.cast_succ, add_mul, one_mul, Real.exp_add]
    apply le_trans (add_le_add_left ih _)
    rw [mul_comm (Real.exp (↑n * a)), ← add_mul, hstep]
    exact le_of_eq (by ring)

noncomputable def spectrum {r : ℕ} (c : Fin r → ℤ) (z : Fin r → ℂ) (h : ℝ) (n : ℕ) : ℂ :=
  (↑(Real.exp ((n : ℝ) * h / 2)) - ↑(Real.exp (-((n : ℝ) * h / 2))) : ℂ) *
    ∑ j : Fin r, (c j : ℂ) * z j ^ n


lemma spectrum_est {r : ℕ} (c : Fin r → ℤ) (z : Fin r → ℂ) {h : ℝ}
    (hh : 0 < h) (hz : ∀ j, ‖z j‖ = 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ n, ‖spectrum c z h n‖ ≤ A * Real.exp (n * (h/2)) := by
  let A := 1 + ∑ j, ‖(c j : ℂ)‖
  have hsum : 0 ≤ ∑ j, ‖(c j : ℂ)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 < A := by unfold A; linarith
  refine ⟨A,hA,?_⟩
  intro n
  have hs : ‖∑ j, (c j : ℂ) * z j ^ n‖ ≤ A := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, norm_pow, hz, one_pow, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  let y := (n : ℝ) * h / 2
  have hy : 0 ≤ y := by unfold y; positivity
  have hdiff : ‖(Real.exp y : ℂ) - ↑(Real.exp (-y))‖ ≤ Real.exp y := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    exact sub_le_self _ (Real.exp_pos _).le
  rw [spectrum, norm_mul, ← mul_div_assoc, mul_comm A]
  exact mul_le_mul hdiff hs (norm_nonneg _) (Real.exp_pos _).le

lemma mu_norm (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h|h|h <;> simp [h]


/-- Möbius inversion only costs a bounded factor on a fixed exponential ray. -/
lemma inverse {h : ℝ} (hh : 0 < h) {f : ℕ → ℝ} {g : ℕ → ℂ}
    (hfg : ∀ n > 0, (∑ k ∈ Nat.divisors n, (k : ℂ) * (f k : ℂ)) = g n)
    {A : ℝ} (hA : 0 < A) (hg : ∀ n : ℕ, ‖g n‖ ≤ A * Real.exp (n * (h/2))) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → (n : ℝ) * |f n| ≤ B * Real.exp (n * (h/2)) := by
  obtain ⟨D,hD,hgeom⟩ := geom (half_pos hh)
  refine ⟨A*D,mul_pos hA hD,?_⟩
  intro n hn
  have hInv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k : ℕ => (k : ℂ) * (f k : ℂ)) (g := g)).mp hfg n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun d k => (ArithmeticFunction.moebius d : ℂ) * g k)] at hInv
  have hsub : n.divisors ⊆ Finset.Icc 1 n :=
    fun _ hk => Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,Nat.divisor_le hk⟩
  calc
    _ = ‖(n : ℂ) * (f n : ℂ)‖ := by rw [norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs]
    _ ≤ ∑ k ∈ n.divisors, A * Real.exp (k * (h/2)) := by
      rw [← hInv]
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mu_norm _)).trans (hg _)
    _ ≤ ∑ k ∈ Finset.Icc 1 n, A * Real.exp (k * (h/2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgeom n) hA.le


/-- Absorb the factor T/n using a quarter of the unused exponential decay. -/
lemma term {n : ℕ} {h T B u : ℝ} (hh : 0 < h) (hn : 1 ≤ n)
    (hT : n * h ≤ T) (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ B * Real.exp (n * (h/2))) :
    T * u ≤ (h+4) * B * Real.exp (T/4) * Real.exp (n * (h/4)) := by
  let d := (T - n * h) / 4
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hmul : T ≤ (h+4) * Real.exp d * n := by
    calc
      T = h * n + 4 * d := by unfold d; ring
      _ ≤ h * n + (4 * d) * n := by
        exact add_le_add_right (le_mul_of_one_le_right (by positivity) hn') _
      _ = (h + 4 * d) * n := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [Real.one_le_exp hd, Real.add_one_le_exp d]
  calc
    T * u ≤ (h+4) * Real.exp d * n * u := mul_le_mul_of_nonneg_right hmul hu
    _ ≤ (h+4) * Real.exp d * (B * Real.exp (n * (h/2))) := by
      rw [mul_assoc _ (n : ℝ)]
      exact mul_le_mul_of_nonneg_left hnu (by positivity)
    _ = (h+4) * B * (Real.exp d * Real.exp (n * (h/2))) := by ring
    _ = _ := by
      rw [← Real.exp_add, show d + n * (h/2) = T/4 + n * (h/4) by unfold d; ring,
        Real.exp_add]
      ring

lemma mass {h B : ℝ} {f : ℕ → ℝ} (hh : 0 < h) (hB : 0 < B)
    (hf : ∀ n : ℕ, 0 < n → (n : ℝ) * |f n| ≤ B * Real.exp (n * (h/2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 0 < T →
      (∑ n ∈ Finset.Icc 1 (⌊T / h⌋₊ : ℕ), |f n|) ≤ C * Real.exp (T / 2) / T := by
  obtain ⟨D,hD,hgeom⟩ := geom (show 0 < h/4 by positivity)
  refine ⟨(h+4)*B*D,by positivity,?_⟩
  intro T hT
  let N := ⌊T / h⌋₊
  have hN : (N:ℝ) * h ≤ T := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  rw [le_div_iff₀ hT, mul_comm, Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (h+4) * B * Real.exp (T/4) * Real.exp (n * (h/4)) := by
      refine Finset.sum_le_sum ?_
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
      exact term hh hn₁ (le_trans (by gcongr) hN) (abs_nonneg _) (hf n hn₁)
    _ ≤ (h+4) * B * Real.exp (T/4) * (D * Real.exp (T/4)) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (hgeom N).trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      exact Real.exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [show T / 2 = T / 4 + T / 4 by ring, Real.exp_add]
      ring
end SpectralGeometry.RayBound

theorem SpectralGeometry.Ray :
    ∀ h : ℝ, 0 < h → ∀ f : ℕ → ℝ,
    (∃ r : ℕ, ∃ c : Fin r → ℤ, ∃ z : Fin r → ℂ, (∀ j, ‖z j‖ = 1) ∧
      ∀ n : ℕ, 0 < n →
        (∑ k ∈ n.divisors, (k : ℂ) * (f k : ℂ)) =
          (↑(Real.exp ((n : ℝ) * h / 2)) - ↑(Real.exp (-((n : ℝ) * h / 2))) : ℂ) *
            ∑ j : Fin r, (c j : ℂ) * z j ^ n) →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      (∑ n ∈ Finset.Icc 1 (⌊T / h⌋₊ : ℕ), |f n|) ≤ C * Real.exp (T / 2) / T := by
  rintro h hh f ⟨r,c,z,hz,hfg⟩
  obtain ⟨A,hA,hg⟩ := SpectralGeometry.RayBound.spectrum_est c z hh hz
  obtain ⟨B,hB,hf⟩ := SpectralGeometry.RayBound.inverse hh hfg hA hg
  obtain ⟨C,hC,h⟩ := SpectralGeometry.RayBound.mass hh hB hf
  exact ⟨C,hC,1,zero_lt_one,fun T hT => h T (zero_lt_one.trans_le hT)⟩
