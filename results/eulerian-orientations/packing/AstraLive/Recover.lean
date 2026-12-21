import AstraLive.Stationary
import AstraLive.Estimate
import AstraLive.Trim

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField

variable {S V E : Type} [Fintype S] [Fintype V] [Fintype E]


theorem port_count {r : ℕ} (f : E × Bool ≃ V × Fin (2*r)) :
    Fintype.card E = r * Fintype.card V := by
  have h := Fintype.card_congr f
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] at h
  nlinarith

private theorem costs (a b c w g : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c < a)
    (hw : 0 < w) (hw' : w < 1) (hg : 0 < g) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ i j, 0 ≤ kernel a b c i j ∧
      kernel a b c i j ≤ T*(g*weight w i*weight w j) := by
  have ha := hc.trans_lt h
  let T := 1 + (a+b+c)/(g*w*w)
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have bit (i) : w ≤ weight w i := by cases i <;> simp [weight,hw'.le]
  refine ⟨T,ht,?_⟩
  intro i j
  have hi := hw.trans_le (bit i)
  have hj := hw.trans_le (bit j)
  have k : 0 ≤ kernel a b c i j ∧ kernel a b c i j ≤ a+b+c := by
    cases i <;> cases j <;> simp only [kernel,ite_true,ite_false,Bool.false_eq_true] <;>
      constructor <;> linarith
  refine ⟨k.1,k.2.trans ?_⟩
  calc
    _ = (a+b+c)/(g*w*w)*(g*w*w) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one; exact bit _; exact bit _

private theorem compare (f : E × Bool ≃ V × S) (U : Finset E)
    (F : (S → Bool) → ℝ) (hp : ∀ c, 0 ≤ F c)
    (A B : Bool → Bool → ℝ) (T : ℝ) (ht : 1 ≤ T)
    (hh : ∀ i j, 0 ≤ A i j ∧ A i j ≤ T*B i j) :
    Z f F A ≤ T ^ (Uᶜ).card *
      ‖total f (fun c => (F c:ℂ)) (fun t i j => if t ∈ U then (A i j:ℂ) else B i j)‖ := by
  let R := fun (t : E) i j => if t ∈ U then A i j else B i j
  let H := ∑ c : V × S → Bool, (∏ v, F (fun i => c (v,i))) *
    ∏ j, R j (c (f (j,false))) (c (f (j,true)))
  have he : total f (fun c => (F c:ℂ)) (fun t i j => if t ∈ U then (A i j:ℂ) else B i j)
      = (H:ℂ) := by
    simp [total,H,R,apply_ite]
  have tp : 0 < T := by linarith
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self H) (by positivity))
  unfold Z H
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  rw [mul_left_comm (T^_)]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hp _)
  have eq : T ^ (Uᶜ).card = ∏ t : E, if t ∈ U then (1:ℝ) else T := by
    rw [show (fun t => if t ∈ U then (1:ℝ) else T) =
      (fun t => if t ∈ Uᶜ then T else 1) by ext t; simp [ite_not]]
    rw [prod_ite_mem,univ_inter,prod_const]
  rw [eq,← prod_mul_distrib]
  apply prod_le_prod₀ (fun j _ => (hh _ _).1)
  intro j _
  by_cases h : j ∈ U
  · simp [h,R]
  simp only [h,ite_false,R]
  exact (hh _ _).2

theorem recover (r : ℕ) (hr : 2 ≤ r) (a b c w g ε : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c < a) (hm : 2*b < a+c)
    (hw : 0 < w) (hw' : w < 1) (hg : 0 < g) (hε : 0 < ε)
    (F : (Slot r → Bool) → ℝ) (D : Bool → ℝ) (l : ℝ)
    (hp : ∀ c, 0 ≤ F c) (hs : ∀ (σ : Equiv.Perm (Slot r)) c, F (c ∘ σ) = F c)
    (hd : ∀ z : ℂ, ‖z‖ < 1 → (∑ c, (F c:ℂ) * ∏ i, if c i then z else 1) ≠ 0)
    (hrep : ∀ i j, g*weight w i*weight w j + l*D i*D j = kernel a b c i j)
    (hkill : ∀ j : Slot r, site F (fun i => if i = j then D else weight w) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V E : Type) [Fintype V] [Fintype E]
      (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r),
      (∀ j b, e.mate (f (j,b)) = f (j,!b)) →
      Z f F (kernel a b c) ≤ (g^r * site F (fun _ => weight w))^Fintype.card V *
        exp (ε * r * Fintype.card V + C * log (Q e 0)) := by
  obtain ⟨K,hK⟩ := estimate _ _ _ _ _ _ hb hc h hm hw.le hw' hg hε
  obtain ⟨T,ht,he⟩ := costs _ _ _ _ _ hb hc h hw hw' hg
  let q := (2:ℝ)*r-1
  have hq : 1 ≤ q := by
    unfold q
    linarith only [show (2:ℝ) ≤ r by exact_mod_cast hr]
  have l2 : 0 < log 2 := log_pos one_lt_two
  have lt := log_nonneg ht
  let N := (2*(K:ℝ))*(2*r)*q^(2*K)
  have nq : 0 ≤ q := by linarith
  refine ⟨N * (log T/log 2),by unfold N; positivity,?_⟩
  intro V E _ _ e f hf
  obtain ⟨U,cut,leaf⟩ := PortLink.remove_short e f hf q hq (sub_add_cancel _ _) K
  let F' := fun c => (F c:ℂ)
  let D' := fun i => (D i:ℂ)
  have wt (i) : (weight w i:ℂ) = spin w i := by cases i <;> simp [weight,spin]
  have ke (i j) : (kernel a b c i j:ℂ) = edge a b c i j := by
    cases i <;> cases j <;> simp [kernel,edge]
  have d0 : ∀ j : Slot r, localForm F' (fun i => if i = j then D' else spin w) = 0 := by
    intro j
    have e' := congrArg Complex.ofReal (hkill j)
    simpa only [site,localForm,F',D',ite_apply,Complex.ofReal_sum,Complex.ofReal_mul,
      Complex.ofReal_prod,Complex.ofReal_zero,apply_ite Complex.ofReal,wt] using e'
  have hp' : ∀ i j, (g:ℂ) * spin w i * spin w j + l * D' i * D' j = edge a b c i j := by
    intro i j
    simpa only [D',Complex.ofReal_add,Complex.ofReal_mul,wt,ke] using congrArg Complex.ofReal (hrep i j)
  have hz := hK V (Slot r) E f U F' D' l (fun σ c => congrArg Complex.ofReal (hs σ c))
    (by intro z hz; convert! hd z hz using 1; congr!) hp'
    (by intro j; convert! d0 j using 1; congr!) leaf
  let J := site F (fun _ => weight w)
  have js : localForm F' (fun _ => spin w) = (J:ℂ) := by
    simp only [F',J,localForm,site,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_mul,wt]
  have j0 : 0 ≤ J := by
    apply sum_nonneg
    intro c _
    apply mul_nonneg (hp _)
    apply prod_nonneg
    intro i _
    simp only [weight]
    split <;> positivity
  have fc := port_count f
  rw [js,fc,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),pow_mul,← mul_pow] at hz
  let B := fun i j => g * weight w i * weight w j
  have eq (t : E) (i j : Bool) :
      (if t ∈ U then (kernel a b c i j : ℂ) else (B i j:ℂ)) =
        if t ∈ U then edge a b c i j else (g:ℂ)*spin w i*spin w j := by
    simp only [B,ke,wt,Complex.ofReal_mul]
  have step := compare f U F hp (kernel a b c) B T ht he
  simp_rw [eq] at step
  refine step.trans ((mul_le_mul_of_nonneg_left hz (by have := zero_le_one.trans ht; positivity)).trans ?_)
  rw [show T ^ (Uᶜ).card = exp ((Uᶜ).card * log T) by
        rw [exp_nat_mul,exp_log (zero_lt_one.trans_le ht)],mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  simp only [N,Nat.cast_mul]
  have c0 := mul_le_mul_of_nonneg_right cut
    (div_nonneg (log_nonneg ht) l2.le)
  rw [mul_assoc _ (log 2),mul_div_cancel₀ _ l2.ne'] at c0
  linarith only [c0]

end PortField
end
