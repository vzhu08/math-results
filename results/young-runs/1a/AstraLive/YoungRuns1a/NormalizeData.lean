import AstraLive.YoungRuns1a.ExpansionData

namespace YoungRuns1a
open YoungRuns
noncomputable section
namespace Setup

variable (S : Setup)

def normalized (c : ℂ) (w : rapidSpace) (s : ℝ) (y : rapidSpace) :=
  S.adjusted c w s (S.N.Q.symm y)

def incoming (c : ℂ) (y : rapidSpace) := S.factor c (S.N.Q.symm y)

structure Coefficients (c : ℂ) (w : rapidSpace) (D : Data) : Prop where
  approx : D.Approximation rapidSpace.subtype probe nearKernel (S.normalized c w)
  k_many : ∀ n j x y, 2 ≤ j → (D.K n x y).coeff j = 0
  k_low : ∀ n x y, n < 3 → (D.K n x y).coeff 1 = 0
  b_low : ∀ i y, i < 3 → D.B i y = 0
  k_first : ∀ x y, (D.K 3 x y).coeff 1 = S.left c w x * S.incoming c y
  b_first : ∀ y, D.B 3 y = S.incoming c y • S.error c w

theorem coefficients {c : ℂ} (hc : c ≠ 0) (w : rapidSpace) :
    ∃ D, S.Coefficients c w D := by
  choose A B hA h0 hb h3 using S.product_adjust hc w
  choose P R hP hr hp3 using S.scalar_adjust hc w
  let D : Data := {
    A := fun n y => A (S.N.Q.symm y) n
    B := fun n y => B (S.N.Q.symm y) n
    K := fun n x y => logLine (P x (S.N.Q.symm y) n) (R x (S.N.Q.symm y) n) }
  refine ⟨D,⟨⟨fun x y => (hP x (S.N.Q.symm y)).scalar,?_⟩,?_,?_,
    fun i y hi => hb _ i hi,?_,fun y => h3 _⟩⟩
  · intro y n
    apply (hA (S.N.Q.symm y) (n+1)).congr
    intro s
    rw [Finset.sum_range_succ',norm_sub_rev]
    simp only [Correction.vectorTrunc, D, normalized, h0, LinearEquiv.apply_symm_apply,
      hb _ 0 (by decide), Submodule.coe_zero, smul_zero, add_zero, pow_zero, one_smul]
    rw [add_comm]
    rfl
  · intro n j x y hj
    simp only [D,logLine_coeff,ite_eq_right (show j ≠ 0 by omega),
      ite_eq_right (show j ≠ 1 by omega)]
  · intro n x y hn
    simp [D,logLine_coeff,hr x _ n hn]
  · intro x y
    simp [D,logLine_coeff,hp3,incoming]

theorem actual_estimates {c : ℂ} (hc : c ≠ 0) (w : rapidSpace) :
    ∃ D, S.Coefficients c w D ∧ D.Estimates actualPair := by
  obtain ⟨D,h⟩ := S.coefficients hc w
  exact ⟨D,h,h.approx.estimates inverse_growth local_left_inverse⟩

theorem detected {c : ℂ} (hc : c ≠ 0) (hd : S.H.right source 0 ≠ 0) :
    ∃ y, S.incoming c y ≠ 0 := by
  refine ⟨S.N.Q source,?_⟩
  rw [incoming,LinearEquiv.symm_apply_apply,factor]
  exact mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (logConstant_pos S.disk.circle.pos).ne') hd) hc

end Setup

theorem conjecture1a_of_corner (S : Setup) {c : ℂ} (hc : c ≠ 0)
    (w : rapidSpace) (b : Lattice)
    (tail : (S.error c w).val = tailDifference b) (sq : ‖b‖^2 = cornerTailSq)
    (orig : S.left c w source = (cornerOrigin : ℂ))
    (pair : S.left c w (S.error c w) = (cornerPairing : ℂ))
    (det : S.H.right source 0 ≠ 0) :
    ¬ EventuallyPRecursive (fun n => (G n : ℂ)) := by
  obtain ⟨D,h⟩ := S.coefficients hc w
  exact conjecture1a_of_wave_data
    ⟨_,b,_,_,tail,sq,orig,pair,h.k_many,h.k_low,h.b_low,h.k_first,h.b_first,S.detected hc det⟩
    h.approx

end
end YoungRuns1a
