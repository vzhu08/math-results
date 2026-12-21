import AstraLive.Labelled

open Finset Real
namespace Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
private theorem rate_eta (E : I → Finset V) (c : ℕ) (hc : 2 ≤ c)
    (hr : ∀ i, 2 ≤ (E i).card) :
    let η := if ∃ i, (E i).card = 2 then √(1/(c:ℝ)) else 1/(c:ℝ)
    1 / (c:ℝ) ≤ η ∧ η ≤ 1 ∧ ∀ i, rate c E i ≤ η^2 := by
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have lo : 0 ≤ 1/(c:ℝ) := by positivity
  have hi := div_le_self zero_le_one hc1
  dsimp only
  split
  · rw [Real.sq_sqrt lo]
    refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_, ?_⟩
    · exact (Real.sqrt_le_sqrt hi).trans_eq Real.sqrt_one
    intro i
    exact one_div_le_one_div_of_le (by linarith : (0:ℝ) < c)
      (le_self_pow₀ hc1 (by have := hr i; omega : (E i).card - 1 ≠ 0))
  · rename_i h
    rw [div_pow,one_pow]
    refine ⟨le_rfl,hi,fun i => ?_⟩
    have ha : 3 ≤ (E i).card := by
      have he : (E i).card ≠ 2 := fun he => h ⟨i,he⟩
      have := hr i
      omega
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (c:ℝ)^2)
      (pow_le_pow_right₀ hc1 (show 2 ≤ (E i).card-1 by omega))

omit [DecidableEq I] in
private theorem sum_degree (E : I → Finset V) (R : ℕ) (hs : ∀ i, (E i).card ≤ R)
    (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    (∑ v, degree E q v) ≤ (R:ℝ) * ∑ i, q i := by
  simp only [degree, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter]
  have he : (univ.filter fun v => v ∈ E i) = E i := by ext; simp
  rw [he, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hs i)) (hq i)

theorem bounded (E : I → Finset V) (c R : ℕ) (hc : 2 ≤ c)
    (hr : ∀ i, 2 ≤ (E i).card ∧ (E i).card ≤ R)
    (M : ℝ) (hm : (∑ i, rate c E i) ≤ M) :
    let q := rate c E
    let V₂ := ∑ i, ∑ j, excess c E q i j
    let η := if ∃ i, (E i).card = 2 then √(1/(c:ℝ)) else 1/(c:ℝ)
    let C := M + 3 + √2 * ((R:ℝ)*M) * √((Nat.choose R 2 : ℝ) * (M+1))
    ∀ A : Set (I → ℕ), |event (hits (c := c) E) A - poisson q A| ≤ C * (V₂ + η) := by
  intro q V₂ η C A
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0:ℝ) < c := by linarith
  have hq (i : I) : 0 ≤ q i := CostAux.rate_nn c E i
  have hM : 0 ≤ M := (sum_nonneg fun i _ => hq i).trans hm
  have hv : 0 ≤ V₂ := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    unfold excess
    split
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (hq i) (hq j)) (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
  obtain ⟨hlo,hhi,he⟩ :
      1 / (c:ℝ) ≤ η ∧ η ≤ 1 ∧ ∀ i, q i ≤ η^2 :=
    rate_eta E c hc fun i => (hr i).1
  have hn : 0 ≤ η := (by positivity : 0 ≤ 1 / (c:ℝ)).trans hlo
  have hW : (∑ i, (q i)^2) ≤ M * η^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg η))
    rw [sum_mul]
    exact sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (he i) (hq i)
  have hD := (sum_degree E R (fun i => (hr i).2) q hq).trans
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
  have aux : 1 / ((c:ℝ)-1) ≤ 2 * η := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_div_assoc]
    exact (div_le_div_iff₀ (by linarith) hc0).mpr (by linarith)
  have hx : V₂ / ((c:ℝ)-1) ≤ V₂ * (2 * η) := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left aux hv
  have soft : (∑ i, (q i)^2) + 3*V₂ ≤ (M+3)*(V₂+η) := by
    have h := mul_le_mul_of_nonneg_left (show η^2 ≤ η by nlinarith) hM
    nlinarith only [hW,h,hn,mul_nonneg hM hv]
  have inside : (∑ i, (q i)^2) + V₂ / ((c:ℝ)-1) ≤ (M+1)*(V₂+η)^2 := by
    nlinarith only [hW,hx,sq_nonneg V₂,sq_nonneg η,
      mul_nonneg hM (sq_nonneg V₂),mul_nonneg hM (mul_nonneg hv hn)]
  apply le_trans (labelled E c R hc hr A)
  unfold C
  rw [add_mul (M+3)]
  refine add_le_add soft ?_
  rw [mul_assoc (√2 * ((R:ℝ)*M))]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hD (by positivity)) ?_ (by positivity) (by positivity)
  rw [← Real.sqrt_sq (add_nonneg hv hn), ← Real.sqrt_mul (by positivity)]
  rw [mul_assoc]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left inside (by positivity))

end Colour
