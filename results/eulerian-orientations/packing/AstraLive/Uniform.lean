import AstraLive.Mgf
import AstraLive.Radial

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

theorem cosh_ge (u : ℝ) : 1 ≤ cosh u := by
  rw [cosh_eq]
  linarith only [add_one_le_exp u,add_one_le_exp (-u)]

theorem sinh_ge {u : ℝ} (hu : 0 ≤ u) : 0 ≤ sinh u := by
  rw [sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))) zero_le_two

theorem dominate (u δ : ℝ) (hu : 0 ≤ u) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (i k : Bool) :
    0 ≤ kernel (cosh u+δ) (sinh u) (cosh u-δ) i k ∧
    kernel (cosh u+δ) (sinh u) (cosh u-δ) i k ≤
      exp δ * kernel (cosh u) (sinh u) (cosh u) i k := by
  have h := cosh_ge u
  have hs := sinh_ge hu
  have hc := mul_le_mul_of_nonneg_right (add_one_le_exp δ) (cosh_pos u).le
  have hb := le_mul_of_one_le_left hs (one_le_exp_iff.mpr hδ)
  cases i <;> cases k <;> simp [kernel] <;> constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h hδ]

theorem weighted (hr : 2 ≤ r) (j A ρ : ℝ)
    (hj : 0 < j) (hj' : j ≤ 1) (hA : A ≠ 0) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V E : Type) [Fintype V] [Fintype E]
      (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r),
      (∀ k b, e.mate (f (k,b)) = f (k,!b)) →
      ∀ (M : Mat) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → (∀ i k, 0 ≤ M i k) →
      (∀ i k, M i k ≤ exp δ * kernel 1 δ 1 i k) →
      (∑ u, mass f M u * exp (Fintype.card V * (j * avg mixed u + j*A * avg bias u))) ≤
        exp ((j*(1+A^2)/2+j^2+2*(ρ+δ)*r)*Fintype.card V + C*log (Q e 0)) := by
  obtain ⟨C,hC,g⟩ := radial hr j |A| ρ hj hj' (abs_pos.mpr hA) hρ
  refine ⟨C,hC,?_⟩
  intro V E _ _ e f hf M δ hδ hd hm hn
  have ha (x : Slot r → Bool) : 0 ≤ alter j x * exp (j*A*bias x) :=
    mul_nonneg (mul_nonneg (local_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg hj.le (ranges hr _).2.1))) (exp_pos _).le
  apply (sum_le_Z hr f M hm j (j*A) hj.le).trans
  apply (mul_le_mul_of_nonneg_left (larger f _ _ _ δ ha hm hn) (exp_pos _).le).trans
  have rev : Z f (fun x => alter j x * exp (j*A*bias x)) (kernel 1 δ 1) =
      Z f (fun x => alter j x * exp (j*|A| *bias x)) (kernel 1 δ 1) := by
    rcases lt_or_gt_of_ne hA with h | h
    · rw [abs_of_neg h,mul_neg,reverse]
    rw [abs_of_pos h]
  rw [rev,boost f hr]
  have hd' := dominate (j*|A|/r) δ (by positivity) hδ hd
  have h := g V E e f hf _ δ (fun i k => (hd' i k).1) (fun i k => (hd' i k).2)
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (exp_pos _).le) (exp_pos _).le).trans
  rw [port_count f,Nat.cast_mul,← exp_add,← exp_add,sq_abs]
  apply le_of_eq
  congr 1
  ring



end PortField
end
