import AstraLive.PressurePack
import AstraLive.Meanfield
import AstraLive.Der

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

private theorem matrices (t : ℝ) (ht : 0 < t) :
    (1 ≤ D t false false ∧ (∀ i k, 0 ≤ D t i k) ∧
      ∀ i k, D t i k ≤ exp t * kernel 1 t 1 i k) ∧
    (1 ≤ B t false false ∧ (∀ i k, 0 ≤ B t i k) ∧
      ∀ i k, B t i k ≤ exp t * kernel 1 t 1 i k) := by
  have a : exp (-t) ≤ exp t := exp_le_exp.mpr (by linarith)
  have b : cosh t ≤ exp t := by rw [cosh_eq]; linarith
  have c : sinh t ≤ exp t * t := by
    have e := factor 1 t zero_lt_one ht
    simp only [div_one,one_mul] at e
    rw [← mul_div_assoc,le_div_iff₀ (sinh_pos_iff.mpr ht),
      one_mul] at e
    exact e.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right b ht.le)
  have h := sinh_ge ht.le
  refine ⟨⟨one_le_exp_iff.mpr ht.le,?_,?_⟩,⟨cosh_ge t,?_,?_⟩⟩ <;>
    intro i k <;> cases i <;> cases k <;> simp [D,B,kernel,a,b,c,h] <;> positivity

private theorem split_mean (f : E × Bool ≃ Port V r) (M : Mat) :
    (∑ u, mass f M u * (avg bias u ^ 2 + 2*avg mixed u)) =
    (∑ u, mass f M u * avg bias u ^ 2) + 2*(∑ u, mass f M u * avg mixed u) := by
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  ring

theorem differential_pack (hr : 2 ≤ r) (ε S : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (V E : Type) [Fintype V] [Fintype E], Fintype.card V = n →
      ∀ (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r),
      (∀ k b, e.mate (f (k,b)) = f (k,!b)) → Q e 0 ≤ (n : ℝ) * (1 + (n:ℝ)*(2*(r:ℝ))) ^ (⌈(log n)^2⌉₊ : ℕ) →
      ∀ s : ℝ, 0 < s → s ≤ S →
      chi₁ f s + s * chi₂ f s ≤ (1+ε)^2 * s * chi f s := by
  filter_upwards [pressure_pack hr ε S hε,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop S)] with n hp hn hS
  intro V E _ _ en e f hf hq s hs hs'
  subst n
  let m := (r:ℝ)*Fintype.card V
  let t := s/m
  have hc : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr hn
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hm : 0 < m := mul_pos (by linarith) hc
  have ht := div_pos hs hm
  have h1 : t ≤ 1 := (div_le_iff₀ hm).mpr (by unfold m; nlinarith)
  have eq : t*r*Fintype.card V ≤ S := by
    rw [mul_assoc]
    exact (div_mul_cancel₀ s hm.ne').le.trans hs'
  obtain ⟨⟨a,b,c⟩,⟨d,g,l⟩⟩ := matrices t ht
  have hd := hp V E rfl e f hf hq (D t) t ht.le h1 eq a b c
  have hb := hp V E rfl e f hf hq (B t) t ht.le h1 eq d g l
  rw [split_mean] at hd
  rw [split_mean,both] at hb
  have hi := insertion f hr hn t
  let R := ∑ u, mass f (B t) u * avg bias u ^ 2
  have d2 : chi₂ f s + R ≤ (1+2*ε)*chi f s := by
    rw [← first_sum]
    change (∑ u, mass f (D t) u * avg bias u ^ 2) + R ≤ (1+2*ε)*Z f localProb (D t)
    unfold R
    linarith only [hd,hb,hi]
  have hz : 0 ≤ chi f s := by
    change 0 ≤ Z f localProb (D t)
    rw [← mass_Z_pack]
    exact sum_nonneg fun u _ => mass_pos f _ b u
  have hr0 : 0 ≤ R := sum_nonneg fun u _ => mul_nonneg (mass_pos f _ g u) (sq_nonneg _)
  have d1 : chi₁ f s ≤ s * R := by
    have eR : R = chi₁ f s * (cosh t / (m*sinh t)) := second_sum f s hs hm
    rw [eR] at hr0 ⊢
    have hpos : 0 < cosh t / (m*sinh t) :=
      div_pos (cosh_pos _) (mul_pos hm (sinh_pos_iff.mpr ht))
    have hp' := nonneg_of_mul_nonneg_left hr0 hpos
    rw [mul_left_comm]
    exact le_mul_of_one_le_right hp' (factor m s hm hs)
  nlinarith only [d1,mul_le_mul_of_nonneg_left d2 hs.le,
    mul_nonneg (sq_nonneg ε) (mul_nonneg hs.le hz)]



end PortField
end
