import AstraLive.Mix
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset Real
namespace PortField

def liftParam (m s t : ℝ) := m * arcosh (cosh (s/m) * cosh (t/m))

set_option maxHeartbeats 650000 in
theorem path (m s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    liftParam m s 0 = s ∧ ∃ u : ℝ → ℝ,
      (∀ t, HasDerivAt (liftParam m s) (u t) t) ∧ u 0 = 0 ∧
      HasDerivAt u (cosh (s/m) / (m*sinh (s/m))) 0 := by
  let q := cosh (s/m)
  let v := fun t : ℝ => arcosh (q * cosh (t/m))
  let u := fun t : ℝ => q * sinh (t/m) / sinh (v t)
  have hsm := div_pos hs hm
  have hq : 1 < q := one_lt_cosh.mpr hsm.ne'
  have h (t) : 1 < q * cosh (t/m) :=
    one_lt_mul_of_lt_of_le hq (one_le_cosh _)
  have hp (t) : 0 < sinh (v t) := sinh_pos_iff.mpr (arcosh_pos (h t))
  have e : v 0 = s/m := by simp [v,q,arcosh_cosh hsm.le]
  have dv (t) : HasDerivAt v
      ((sinh (v t))⁻¹ * (q * (sinh (t/m) * (1/m)))) t := by
    have ht := (hasDerivAt_id' t).div_const m
    have aux {y : ℝ} (hy : 1 < y) :
        HasDerivAt arcosh (sinh (arcosh y))⁻¹ y := by
      rw [sinh_arcosh hy.le]
      exact hasDerivAt_arcosh hy
    have z : HasDerivAt (fun y => q*cosh (y/m)) (q * (sinh (t/m) * (1/m))) t :=
      ht.cosh.const_mul q
    have z' := (aux (h t)).comp t z
    exact z'
  refine ⟨?_,u,?_,by simp [u],?_⟩
  · change m*v 0 = s
    rw [e,mul_div_cancel₀ _ hm.ne']
  · intro t
    convert (dv t).const_mul m using 1 <;> try rfl
    unfold u
    field_simp
  · have ht := (hasDerivAt_id' (0:ℝ)).div_const m
    convert (ht.sinh.const_mul q).fun_div (dv 0).sinh (hp 0).ne' using 1
    have hs' := hp 0
    rw [e] at hs'
    rw [e]
    simp only [zero_div,sinh_zero,cosh_zero,mul_zero,zero_mul,sub_zero,one_mul]
    unfold q
    field_simp

theorem transferred {I : Type} [Fintype I] (p X : I → ℝ)
    (m s : ℝ) (hm : 0 < m) (hs : 0 < s) (f f₁ f₂ : ℝ → ℝ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df' : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (e : ∀ t, (∑ i, p i * exp (t * X i)) = f (liftParam m s t)) :
    (∑ i, p i * X i ^ 2) = f₁ s * (cosh (s/m) / (m*sinh (s/m))) := by
  obtain ⟨h0,u,du,hu,d0⟩ := path m s hm hs
  have w : (fun t => ∑ i, p i * X i * exp (t * X i)) =
      fun t => f₁ (liftParam m s t) * u t := by
    funext t
    have a := moments p X t
    rw [funext e] at a
    exact a.unique ((df _).comp t (du t))
  have b := moments (fun i => p i * X i) X 0
  rw [w] at b
  have eq := b.unique (((df' _).comp 0 (du 0)).fun_mul d0)
  simpa [hu,h0,Function.comp_def,mul_assoc,← sq] using eq

theorem sinh_est (x : ℝ) (hx : 0 ≤ x) : sinh x ≤ x*cosh x := by
  let g : ℝ → ℝ := fun y => y * cosh y - sinh y
  have hg (y : ℝ) : HasDerivAt g (y * sinh y) y := by
    rw [show y * sinh y = 1 * cosh y + y * sinh y - cosh y by ring]
    exact ((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub
      (Real.hasDerivAt_sinh y)
  have hd : Differentiable ℝ g := fun y => (hg y).differentiableAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
      hd.continuous.continuousOn hd.differentiableOn
    intro y hy
    have hy0 : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
    rw [(hg y).deriv]
    apply mul_nonneg hy0
    rw [Real.sinh_eq]
    have he : exp (-y) ≤ exp y := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (sub_nonneg.mpr he) (by linarith)
  have h : g 0 ≤ g x :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at h
  exact sub_nonneg.mp h


theorem factor (m s : ℝ) (hm : 0 < m) (hs : 0 < s) :
    1 ≤ s * (cosh (s/m) / (m*sinh (s/m))) := by
  have h := div_pos hs hm
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos hm (sinh_pos_iff.mpr h)),one_mul]
  have he := mul_le_mul_of_nonneg_left (sinh_est _ h.le) hm.le
  rwa [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at he

end PortField
end
