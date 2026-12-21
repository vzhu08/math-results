import AstraLive.Disk
import AstraLive.Scal
import AstraLive.Recover

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E S : Type} [Fintype V] [Fintype E] [Fintype S]

theorem larger (f : E × Bool ≃ V × S) (F : (S → Bool) → ℝ)
    (M N : Mat) (δ : ℝ) (hp : ∀ u, 0 ≤ F u) (hm : ∀ i k, 0 ≤ M i k)
    (hn : ∀ i k, M i k ≤ exp δ * N i k) :
    Z f F M ≤ exp (Fintype.card E * δ) * Z f F N := by
  have hδ : exp (Fintype.card E * δ) = ∏ _j : E, exp δ := by
    rw [Real.exp_nat_mul, Finset.prod_const, Finset.card_univ]
  unfold Z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [mul_left_comm (exp (Fintype.card E * δ))]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => hp _)
  rw [hδ, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => hm _ _) (fun _ _ => hn _ _)


theorem radial (hr : 2 ≤ r) (j A ρ : ℝ)
    (hj : 0 < j) (hj' : j ≤ 1) (hA : 0 < A) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V E : Type) [Fintype V] [Fintype E]
      (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r),
      (∀ k b, e.mate (f (k,b)) = f (k,!b)) →
      ∀ (M : Mat) (δ : ℝ), (∀ i k, 0 ≤ M i k) →
      (∀ i k, M i k ≤ exp δ *
        kernel (cosh (j*A/r)) (sinh (j*A/r)) (cosh (j*A/r)) i k) →
      Z f (dual j) M ≤ exp ((j*(1+A^2)/2 + (2*ρ+δ)*r)*Fintype.card V +
        C*log (Q e 0)) := by
  let t := j*A/r
  let c := cosh t
  let b := sinh t
  let a := c + (exp ρ-1)/c
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ht : 0 < t := by unfold t; positivity
  have hc : 0 < c := cosh_pos _
  have hb : 0 < b := by
    unfold b
    rw [sinh_eq]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr (by linarith))) zero_lt_two
  have bc : b < c := by
    unfold b c
    rw [cosh_eq,sinh_eq]
    linarith [exp_pos (-t)]
  have ha : c < a := lt_add_of_pos_right _ (div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hρ)) hc)
  have hd : a*c-b^2 = exp ρ := by
    unfold a
    rw [add_mul,div_mul_cancel₀ _ hc.ne']
    have e : c^2-b^2 = 1 := cosh_sq_sub_sinh_sq t
    linarith
  have hn : b^2 < a*c := sub_pos.mp (hd.symm ▸ exp_pos ρ)
  have : Nonempty (Slot r) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hp,h0,hf⟩ := dual_pos hr j hj.le hj'
  obtain ⟨w,hw,hw',hv,hg,hrep,hkill⟩ :=
    critical _ hp h0 (dual_sym j) hf a b c hb hc ha hn
  let v := c-2*b*w+a*w^2
  let g := (a*c-b^2)/v
  obtain ⟨C,hC,h⟩ := recover r hr a b c w g ρ hb.le hc.le ha (by linarith) hw hw' hg hρ
    _ _ _ hp (dual_sym j) (circle hr j hj.le) hrep (fun k => by
      refine Eq.trans ?_ (hkill k)
      congr 1
      funext i
      by_cases hi : i = k <;> simp [hi])
  have gp := product_bound hr w j A a ρ hj.le hw hw' ha.le hd hv hg
  have hgp : 0 ≤ g^r * site (dual (r := r) j) (fun _ => weight w) := by
    apply mul_nonneg (pow_nonneg hg.le _)
    apply sum_nonneg
    intro u _
    apply mul_nonneg (hp _)
    apply prod_nonneg
    intro i _
    simp only [weight]
    split <;> positivity
  refine ⟨C,hC,?_⟩
  intro V E _ _ e f he M δ hm hn'
  have me (i k) : M i k ≤ exp δ * kernel a b c i k := by
    apply (hn' i k).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    change kernel c b c i k ≤ _
    cases i <;> cases k <;> simp [kernel,ha.le]
  apply (larger f _ M _ δ hp hm me).trans
  apply (mul_le_mul_of_nonneg_left (h V E e f he) (exp_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hgp gp (Fintype.card V)) (exp_pos _).le) (exp_pos _).le).trans
  rw [port_count f,Nat.cast_mul,← exp_nat_mul,← exp_add,← exp_add]
  apply le_of_eq
  congr 1
  ring

end PortField
end
