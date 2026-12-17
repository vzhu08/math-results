import AstraLive.Uniform
import AstraLive.Conc

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

theorem mass_one (f : E × Bool ≃ Port V r) (M : Mat) (hm : ∀ i k, 0 ≤ M i k)
    (h0 : 1 ≤ M false false) : 1 ≤ ∑ u, mass f M u := by
  apply le_trans _ (single_le_sum (f := mass f M) (fun u _ => mass_pos f M hm u)
    (mem_univ (fun _ => false)))
  simp only [mass,local_zero,prod_const_one,one_mul]
  rw [prod_const,card_univ]
  exact one_le_pow₀ h0

theorem mass_Z (f : E × Bool ≃ Port V r) (M : Mat) :
    ∑ u, mass f M u = Z f localProb M := by rw [Z_sum]; rfl

theorem absorb_log (C S α : ℝ) (ha : 0 < α) :
    ∀ᶠ n : ℕ in atTop, S + C*log n ≤ α*n := by
  have h1 : Tendsto (fun x : ℝ => S / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 := isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul C
  have h := h1.add h2
  simp only [id_eq,mul_zero,add_zero] at h
  filter_upwards [((h.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds ha)), eventually_gt_atTop 0] with n hn hn'
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  apply (div_le_iff₀ hn0).mp
  rw [add_div,mul_div_assoc]
  exact le_of_lt hn

theorem pressure (hr : 2 ≤ r) (ε S : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Fintype V] [Fintype E], Fintype.card V = n →
      ∀ (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r),
      (∀ k b, e.mate (f (k,b)) = f (k,!b)) → Q e 0 ≤ n →
      ∀ (M : Mat) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → δ*r*n ≤ S → 1 ≤ M false false →
      (∀ i k, 0 ≤ M i k) → (∀ i k, M i k ≤ exp δ * kernel 1 δ 1 i k) →
      (∑ u, mass f M u * (avg bias u ^ 2 + 2*avg mixed u)) ≤
         (1+ε) * Z f localProb M := by
  obtain ⟨G,η,hG,hη,bound⟩ := control ε hε
  let j := min 1 (ε/32)
  have hj : 0 < j := lt_min zero_lt_one (by positivity)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  let ρ := j^2/(2*r)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have cρ : 2*ρ*r = j^2 := by unfold ρ; field_simp
  let α := j*ε/8-2*j^2
  have hα : 0 < α := by
    unfold α
    have bj : j ≤ ε/32 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left bj hj.le]
  have ev : ∀ᶠ n : ℕ in atTop, ∀ A ∈ G, ∀ (V E : Type) [Fintype V] [Fintype E],
      Fintype.card V = n → ∀ (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r),
      (∀ k b, e.mate (f (k,b)) = f (k,!b)) → Q e 0 ≤ n →
      ∀ (M : Mat) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → δ*r*n ≤ S →
      (∀ i k, 0 ≤ M i k) → (∀ i k, M i k ≤ exp δ * kernel 1 δ 1 i k) →
      (∑ u, mass f M u * exp (n * (j * avg mixed u + j*A * avg bias u))) ≤
        η * exp (n * (j*(1+A^2)/2+j*ε/8)) := by
    rw [eventually_all_finset]
    intro A hA
    obtain ⟨C,hC,t⟩ := weighted hr j A ρ hj (min_le_left _ _) (hG A hA) hρ
    filter_upwards [absorb_log C (2*S-log η) α hα,eventually_ge_atTop 1] with n hn hn1
    intro V E _ _ he e f hf hq M δ hδ hd hs hm hm'
    have ht := t V E e f hf M δ hδ hd hm hm'
    rw [he] at ht
    apply ht.trans
    have hq0 : 0 ≤ Q e 0 := by
      rw [Q]
      exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (Nat.cast_nonneg _)
    have lq : log (Q e 0) ≤ log n := by
      rcases hq0.eq_or_lt with h | h
      · rw [← h,log_zero]
        exact log_nonneg (by exact_mod_cast hn1)
      exact log_le_log h hq
    conv_rhs => lhs; rw [← exp_log hη]
    rw [← exp_add,exp_le_exp]
    unfold α at hn
    nlinarith only [hn,hs,mul_le_mul_of_nonneg_left lq hC,
      congrArg (fun x : ℝ => x*n) cρ]
  filter_upwards [ev] with n hn
  intro V E _ _ he e f hf hq M δ hδ hd hs h0 hm hm'
  rw [← mass_Z]
  apply bound _ _ _ _ n j (Nat.cast_nonneg _) hj.le (mass_pos f M hm) (mass_one f M hm h0)
    (fun u => (averages hr u).1) (fun u => (averages hr u).2.2)
  exact fun A hA => hn A hA V E he e f hf hq M δ hδ hd hs hm hm'



end PortField
end
