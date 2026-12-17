import AstraLive.Defs

noncomputable section
namespace Escape
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iter_add (T : E ≃L[ℝ] E) (i j : ℤ) (x : E) :
    (T ^ (i+j)) x = (T ^ i) ((T ^ j) x) := by rw [zpow_add]; rfl

lemma invariant (T : E ≃L[ℝ] E) (j : ℤ) {x : E} (hx : escapes T x) :
    escapes T ((T ^ j) x) := by
  intro M
  obtain ⟨i,h⟩ := hx M
  exact ⟨i-j,by rw [← iter_add,sub_add_cancel]; exact h⟩

def restricted (T : E ≃L[ℝ] E) : {x : E // escapes T x} ≃ₜ {x : E // escapes T x} := by
  have hf (x : E) (hx : escapes T x) : escapes T (T x) := by
    simpa only [zpow_one] using invariant T 1 hx
  have hb (x : E) (hx : escapes T x) : escapes T (T.symm x) := by
    have h := invariant T (-1) hx
    rw [zpow_neg,zpow_one] at h
    exact h
  exact {
    toFun := fun x => ⟨T x.val,hf x.val x.property⟩
    invFun := fun x => ⟨T.symm x.val,hb x.val x.property⟩
    left_inv := fun x => Subtype.ext (T.symm_apply_apply x.val)
    right_inv := fun x => Subtype.ext (T.apply_symm_apply x.val)
    continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _
  }

lemma shift_iter (T : E ≃L[ℝ] E) (g : E ≃ₜ E) (h : E → E)
    (he : ∀ x, h (g x) = T (h x)) (n : ℤ) (x : E) :
    h ((g ^ n) x) = (T ^ n) (h x) := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero]; rfl
  | succ i ih =>
    rw [add_comm,zpow_add,zpow_one,Homeomorph.mul_apply,he,ih,iter_add,zpow_one]
  | pred i ih =>
    apply T.injective
    rw [← he]
    change h ((g * g ^ (-↑i-1 : ℤ)) x) = (T * T ^ (-↑i-1 : ℤ)) (h x)
    have h1 : g * g ^ (-↑i-1 : ℤ) = g ^ (-↑i : ℤ) := by
      simpa only [zpow_one, show 1 + (-↑i-1 : ℤ) = -↑i by ring] using
        (zpow_add g 1 (-↑i-1 : ℤ)).symm
    have h2 : T * T ^ (-↑i-1 : ℤ) = T ^ (-↑i : ℤ) := by
      simpa only [zpow_one, show 1 + (-↑i-1 : ℤ) = -↑i by ring] using
        (zpow_add T 1 (-↑i-1 : ℤ)).symm
    rw [h1,h2]; exact ih

theorem conjugate (T : E ≃L[ℝ] E) (hd : deletable T) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E ≃ₜ E, (∀ x, ‖g x - T x‖ ≤ ε/2) ∧
      ∀ y : E, ∀ M : ℝ, ∃ j : ℤ, M < ‖(g ^ j) y‖ := by
  let L := ‖T.toContinuousLinearMap‖
  have hL : 0 ≤ L := norm_nonneg _
  let η := (ε/2)/(1+L)
  have ht : 0 < η := by unfold η; positivity
  obtain ⟨h,hh⟩ := hd η ht
  let g := h.trans ((restricted T).trans h.symm)
  let f := fun x => (h x).val
  have he (x) : f (g x) = T (f x) := by
    change (h (h.symm ((restricted T) (h x)))).val = _
    rw [h.apply_symm_apply]; rfl
  refine ⟨g,fun x => ?_,fun y M => ?_⟩
  · have a : ‖g x - f (g x)‖ ≤ η := (norm_sub_rev _ _).le.trans (hh _)
    have b : ‖T (f x) - T x‖ ≤ L*η := by
      rw [← map_sub]
      exact (T.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hh x) hL)
    rw [he] at a
    calc
      _ ≤ ‖g x - T (f x)‖ + ‖T (f x) - T x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ η + L*η := add_le_add a b
      _ = ε/2 := by rw [← one_add_mul, mul_div_cancel₀ _ (by positivity : (1:ℝ)+L ≠ 0)]
  · obtain ⟨j,hj⟩ := (h y).property (M + η)
    change M + η < ‖(T ^ j) (f y)‖ at hj
    rw [← shift_iter T g f he] at hj
    refine ⟨j,?_⟩
    have a : ‖f ((g ^ j) y) - (g ^ j) y‖ ≤ η := hh _
    linarith [norm_le_norm_sub_add (f ((g ^ j) y)) ((g ^ j) y)]

end Escape
