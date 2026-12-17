import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset Filter
namespace PortTube

def Small (z : ℕ → ℕ → ℂ) (d : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ‖z n k‖ ≤ ε * d n

private theorem mixed (x y c : ℂ) (j k : ℕ) (he : y = x + c*x*y) :
    x^j*y^(k+1) = x^(j+1)*y^k + c*(x^(j+1)*y^(k+1)) := by
  calc
    x^j*y^(k+1) = x^j * (y^k * y) := by rw [pow_succ y k]
    _ = x^j * (y^k * (x + c*x*y)) :=
      congrArg (fun z : ℂ => x^j * (y^k * z)) he
    _ = x^(j+1)*y^k + c*(x^(j+1)*y^(k+1)) := by
      rw [pow_succ x j, pow_succ y k]
      ring

theorem shift (d : ℕ → ℕ) (x y : (n : ℕ) → Fin (d n) → ℂ) (c : ℕ → ℂ)
    (hx : ∀ n i, ‖x n i‖ ≤ 1) (hy : ∀ n i, ‖y n i‖ ≤ 1)
    (hc : ∀ n, ‖c n‖ ≤ 1/2) (he : ∀ n i, y n i = x n i + c n * x n i * y n i)
    (h : Small (fun n k => ∑ i, x n i ^ k) d) :
    Small (fun n k => ∑ i, y n i ^ k) d := by
  let S := fun (n j k : ℕ) => ∑ i, x n i ^ j * y n i ^ k
  have triv (n j k : ℕ) : ‖S n j k‖ ≤ (d n:ℝ) := by
    unfold S
    refine (norm_sum_le _ _).trans ?_
    have le (i) : ‖x n i ^ j * y n i ^ k‖ ≤ 1 := by
      rw [norm_mul,norm_pow,norm_pow]
      exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (hx n i))).trans
        (pow_le_one₀ (norm_nonneg _) (hy n i))
    simpa using sum_le_sum (s:=univ) (fun i _ => le i)
  have aux (k j : ℕ) (hp : 0 < j+k) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n : ℕ in atTop, ‖S n j k‖ ≤ ε * d n := by
    induction k generalizing j ε with
    | zero => simpa [S] using h j (by omega) ε hε
    | succ k ih =>
      have iter (L j : ℕ) : ∀ᶠ n : ℕ in atTop,
          ‖S n j (k+1)‖ ≤ (ε/2 + (1/2:ℝ)^L) * d n := by
        induction L generalizing j with
        | zero =>
          exact Eventually.of_forall fun n => (triv _ _ _).trans
            (le_mul_of_one_le_left (by positivity) (by rw [pow_zero]; linarith))
        | succ L prev =>
          filter_upwards [ih (j+1) (by omega) (ε/4) (by positivity),prev (j+1)] with n a b
          have recu : S n j (k+1) = S n (j+1) k + c n * S n (j+1) (k+1) := by
            unfold S
            rw [mul_sum,← sum_add_distrib]
            exact sum_congr rfl fun i _ => mixed _ _ _ _ _ (he n i)
          rw [recu]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul,pow_succ]
          refine (add_le_add a (mul_le_mul (hc n) b (norm_nonneg _) (by norm_num))).trans ?_
          exact le_of_eq (by ring)
      obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1/2:ℝ) < 1)
      filter_upwards [iter L j] with n hn
      exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  intro k hk ε hε
  simpa [S] using aux k 0 (by omega) ε hε

theorem tube (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (d : ℕ) (r : Fin d → ℂ),
      (∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → ∀ i, δ ≤ ‖(s:ℂ)-r i‖) →
      (∀ k : ℕ, 0 < k → k ≤ K → ∑ i, ((0:ℂ)-r i)⁻¹ ^ k = 0) →
      ∀ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 → ‖∑ i, ((s:ℂ)-r i)⁻¹‖ ≤ ε * d := by
  by_contra! h
  choose d r hd zero s hs bad using h
  obtain ⟨m,hm⟩ := exists_nat_gt (2/δ)
  have mp : (0:ℝ) < m := lt_trans (by positivity) hm
  let t := fun j n : ℕ => (j:ℝ)*s n/m
  let w := fun (j n : ℕ) (i : Fin (d n)) => (t j n:ℂ) - r n i
  let z := fun (j n : ℕ) (i : Fin (d n)) => (δ:ℂ)*(w j n i)⁻¹
  have dist (j : ℕ) (hj : j ≤ m) (n i) : δ ≤ ‖w j n i‖ := by
    apply hd
    obtain ⟨a,b⟩ := hs n
    exact ⟨by unfold t; positivity, (div_le_one mp).mpr
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) b).trans (Nat.cast_le.mpr hj))⟩
  have bound (j : ℕ) (hj : j ≤ m) (n i) : ‖z j n i‖ ≤ 1 := by
    rw [show z j n i = (δ:ℂ)/(w j n i) from (div_eq_mul_inv _ _).symm,norm_div,
      Complex.norm_real,Real.norm_of_nonneg hδ.le]
    exact (div_le_one (hδ.trans_le (dist j hj n i))).mpr (dist j hj n i)
  have sm (j : ℕ) (hj : j ≤ m) : Small (fun n k => ∑ i, z j n i ^ k) d := by
    induction j with
    | zero =>
      intro k hk a ha
      filter_upwards [eventually_ge_atTop k] with n hn
      simp only [z,w,t,Nat.cast_zero,zero_mul,zero_div,Complex.ofReal_zero,mul_pow,
        ← mul_sum,zero n k hk hn,mul_zero,norm_zero]
      positivity
    | succ j ih =>
      let c := fun n => -((s n:ℂ)/m)/(δ:ℂ)
      have h0 := Nat.le_of_succ_le hj
      refine shift d (z j) (z (j+1)) c (bound j h0) (bound _ hj) ?_ ?_ (ih h0)
      · intro n
        obtain ⟨a,b⟩ := hs n
        unfold c
        rw [norm_div,norm_neg,norm_div,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg hδ.le,Real.norm_of_nonneg a,Complex.norm_natCast]
        rw [div_le_iff₀ hδ,div_le_iff₀ mp]
        linarith only [b,(div_lt_iff₀ hδ).mp hm]
      · intro n i
        have hn : w j n i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (dist j h0 n i))
        have hn' : w (j+1) n i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (dist _ hj n i))
        have eq : w (j+1) n i = w j n i + (s n:ℂ)/m := by
          unfold w t
          push_cast
          ring
        have dp : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
        unfold z c
        field_simp
        rw [eq]
        ring
  obtain ⟨n,hn⟩ := (sm m le_rfl 1 (by decide) (δ*ε) (by positivity)).exists
  have ht : t m n = s n := by unfold t; field_simp
  simp only [z,w,pow_one,ht,← mul_sum,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hδ.le,mul_assoc] at hn
  exact (bad n).not_ge (le_of_mul_le_mul_left hn hδ)

end PortTube
