import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Finset Real
open scoped Classical
namespace PortField

theorem grid (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Finset ℝ, (∀ a ∈ G, a ≠ 0) ∧
      ∀ x : ℝ, |x| ≤ 1 → ∃ a ∈ G, (x-a)^2 < ε/4 := by
  let U := fun a : {a : ℝ // a ≠ 0} => {x : ℝ | (x-a.val)^2 < ε/4}
  have op (a) : IsOpen (U a) :=
    isOpen_lt ((continuous_id.sub continuous_const).pow 2) continuous_const
  have cover : Set.Icc (-1:ℝ) 1 ⊆ ⋃ a, U a := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_cases hx : x = 0
    · refine ⟨⟨√(ε/8),(sqrt_pos.mpr (by positivity)).ne'⟩,?_⟩
      change (x-√(ε/8))^2 < ε/4
      rw [hx,zero_sub,neg_sq,sq_sqrt (by positivity)]
      linarith
    refine ⟨⟨x,hx⟩,?_⟩
    change (x-x)^2 < ε/4
    rw [sub_self,zero_pow (by decide)]
    positivity
  obtain ⟨g,hg⟩ := isCompact_Icc.elim_finite_subcover U op cover
  refine ⟨g.image Subtype.val,?_,?_⟩
  · intro a ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    exact b.property
  intro x hx
  obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp (hg (abs_le.mp hx))
  exact ⟨_,mem_image_of_mem _ ha,h⟩

private theorem gap_one (ε a x m : ℝ) (h : 1+ε/2 < x^2+2*m) (ha : (x-a)^2 < ε/4) :
    (1+a^2)/2+ε/8 ≤ m+a*x := by
  have hsq : (x-a)^2 = x^2 - 2*(a*x) + a^2 := by ring
  rw [hsq] at ha
  linarith only [h, ha]


theorem control (ε : ℝ) (hε : 0 < ε) :
    ∃ (G : Finset ℝ) (η : ℝ), (∀ a ∈ G, a ≠ 0) ∧ 0 < η ∧
    ∀ (I : Type) [Fintype I] (p x m : I → ℝ) (n j : ℝ),
      0 ≤ n → 0 ≤ j → (∀ i, 0 ≤ p i) → 1 ≤ ∑ i, p i →
      (∀ i, |x i| ≤ 1) → (∀ i, m i ≤ 1) →
      (∀ a ∈ G, (∑ i, p i * exp (n * (j*m i + j*a*x i))) ≤
        η * exp (n * (j*(1+a^2)/2+j*ε/8))) →
      (∑ i, p i * (x i^2 + 2*m i)) ≤ (1+ε) * ∑ i, p i := by
  obtain ⟨G,hG,cover⟩ := grid ε hε
  let η := ε / (6*(G.card+1:ℝ))
  refine ⟨G,η,hG,by unfold η; positivity,?_⟩
  intro I _ p x m n j hn hj hp ht hx hm he
  let b := fun a : ℝ => n*(j*(1+a^2)/2+j*ε/8)
  let F := fun i a => exp (-b a)*(p i * exp (n*(j*m i+j*a*x i)))
  have hF (i a) : 0 ≤ F i a := mul_nonneg (exp_pos _).le (mul_nonneg (hp _) (exp_pos _).le)
  have bd (i) : p i * (x i^2+2*m i) ≤
      (1+ε/2) * p i + 3 * ∑ a ∈ G, F i a := by
    by_cases good : x i^2+2*m i ≤ 1+ε/2
    · rw [mul_comm (p i)]
      exact (mul_le_mul_of_nonneg_right good (hp i)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => hF _ _)))
    obtain ⟨a,ha,h⟩ := cover (x i) (hx i)
    have hg := gap_one ε a (x i) (m i) (lt_of_not_ge good) h
    have c : b a ≤ n*(j*m i+j*a*x i) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hg hj]) hn
    have t : p i ≤ F i a := by
      unfold F
      rw [mul_left_comm,← exp_add]
      exact le_mul_of_one_le_right (hp i) (one_le_exp_iff.mpr (by linarith only [c]))
    have p3 := t.trans (single_le_sum (f := F i) (fun a _ => hF i a) ha)
    have h3 : x i^2 + 2*m i ≤ 3 := by
      nlinarith [hm i,(abs_le.mp (hx i)).1,(abs_le.mp (hx i)).2]
    nlinarith only [mul_le_mul_of_nonneg_left h3 (hp i),p3,mul_nonneg hε.le (hp i),hp i]
  have hc : (∑ i, ∑ a ∈ G, F i a) ≤ (G.card:ℝ)*η := by
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro a ha
    unfold F
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left (he a ha) (exp_pos _).le).trans
    change exp (-b a) * (η*exp (b a)) ≤ η
    rw [mul_left_comm,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have heta : 3*((G.card:ℝ)*η) ≤ ε/2 := by
    unfold η
    field_simp
    linarith
  apply (sum_le_sum (s := univ) (fun i _ => bd i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  nlinarith only [heta,hc,mul_le_mul_of_nonneg_left ht hε.le]

end PortField
end
