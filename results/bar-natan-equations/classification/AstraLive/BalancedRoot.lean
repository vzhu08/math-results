import AstraLive.Restoration
import AstraLive.ScalarRoot
import AstraLive.RootAnalytic
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

def IsRoot (F : Fn) (x y z : ℝ) :=
  F (x,y) * D z + F (y,x) * D (z + (x-y)/2) = 1

variable {F : Fn}

lemma unique_root (h : Profile F) (x y : ℝ) : ∃! z, IsRoot F x y z :=
  root_exists (h.pos x y) (h.pos y x) ((x-y)/2)

lemma root_flip {x y z : ℝ} (hz : IsRoot F x y z) : IsRoot F y x (z + (x-y)/2) := by
  unfold IsRoot
  rw [show z + (x-y)/2 + (y-x)/2 = z by ring,add_comm]
  exact hz

lemma root_neg (h : Profile F) {x y z : ℝ} (hz : IsRoot F y x z) : IsRoot F (-x) (-y) z := by
  unfold IsRoot
  rw [h.neg,h.neg,show -x - -y = y-x by ring]
  exact hz

lemma root_anti (h : Profile F) (x : ℝ) : IsRoot F x (-x) (-log (E x)) := by
  by_cases hx : x = 0
  · simp [hx,IsRoot,h.zero,D]
    norm_num
  unfold IsRoot
  rw [show (x - -x)/2 = x by ring]
  apply mul_left_cancel₀ hx
  have hw : -log (E x) + x = -log (E (-x)) := by rw [log_negE]; ring
  have he := anti_factor h (-x) _ hw
  rw [neg_neg] at he
  rw [mul_add,anti_factor h _ _ rfl]
  linarith

private lemma root_A (h : Profile F) {U : Fn} (he : ∀ x y, IsRoot F x y (U (x,y))) : A U := by
  let t : Fn := fun v => (v.1-v.2)/2
  let G : P × ℝ → ℝ := fun p =>
    F p.1 * D p.2 + F (p.1.2,p.1.1) * D (p.2 + t p.1) - 1
  apply root_analytic G U
  · intro p
    have ht : AnalyticAt ℝ t p.1 := (analyticAt_fst.sub analyticAt_snd).div_const
    have hw : AnalyticAt ℝ (fun v : P × ℝ => v.2 + t v.1) p :=
      analyticAt_snd.add (ht.comp analyticAt_fst)
    have hd := (anaD _).comp (f := fun v : P × ℝ => v.2 + t v.1) hw
    exact ((((h.1 p.1).comp analyticAt_fst).mul ((anaD p.2).comp analyticAt_snd)).add
      (((h.1.flip p.1).comp analyticAt_fst).mul hd)).sub analyticAt_const
  · rintro ⟨x,y⟩ z
    change (_ - 1 = 0) ↔ _
    rw [sub_eq_zero]
    exact ⟨fun hz => (unique_root h x y).unique hz (he x y),fun hz => hz ▸ he x y⟩
  · rintro ⟨x,y⟩
    let a := U (x,y)
    let b := t (x,y)
    have hd := (derD (a+b)).comp a ((hasDerivAt_id' a).add_const b)
    exact ⟨_,add_pos (mul_pos (h.pos x y) (derDp a))
      (mul_pos (h.pos y x) (mul_pos (derDp (a+b)) one_pos)),
      (((derD a).const_mul (F (x,y))).add (hd.const_mul (F (y,x)))).sub_const 1⟩

lemma analytic_root (h : Profile F) :
    ∃ U : Fn, A U ∧ Shift U ∧ (∀ x, U (x,-x) = -log (E x)) ∧
      ∀ x y, IsRoot F x y (U (x,y)) := by
  let U : Fn := fun p => (unique_root h p.1 p.2).exists.choose
  have he (x y : ℝ) : IsRoot F x y (U (x,y)) := (unique_root h x y).exists.choose_spec
  exact ⟨U,root_A h he,fun x y => (unique_root h y x).unique (he y x) (root_flip (he x y)),
    fun x => (unique_root h x (-x)).unique (he x (-x)) (root_anti h x),he⟩

end
end BarNatan.AnalyticPair
