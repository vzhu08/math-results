import AstraLive.ProfileFacts
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

variable {F : Fn} {p : Pair}

def Factor (F : Fn) (p : Pair) := ∀ x y, q p x y = F (x,y) * D (u p x y)
def Shift (U : Fn) := ∀ x y, U (y,x) = U (x,y) + (x-y)/2

lemma Factor.eq (he : Factor F p) (x y : ℝ) :
    E (-u p x y) * q p x y = F (x,y) := by rw [he, DE_mul]

private lemma factor_of_solves (h : Profile F) (hp : solves p) : Factor F p := by
  have hq := (qA hp.1 hp.2.1).cont
  have hu := (uA hp.1 hp.2.1).cont
  intro x y
  have hc : Continuous (fun b : ℝ => (x,b)) := continuous_const.prodMk continuous_id
  refine off_point (g := fun b => q p x b) (h := fun b => F (x,b) * D (u p x b))
    (hq.comp hc) ((h.1.cont.comp hc).mul (Dcont.comp (hu.comp hc))) 0 ?_ y
  intro b hb
  apply mul_left_cancel₀ (Ep (-u p x b)).ne'
  rw [DE_mul]
  apply mul_left_cancel₀ hb
  linarith only [(hp.2.2 x b).1,h.2 x b]

private lemma reduce_second (h : Profile F) (he : Factor F p) (x y : ℝ) :
    (y * (1 + x * E (-u p x y) * q p x y) + x * exp ((x+y)/2 - u p x y) =
      exp x * (x+y) * (1 - x * E (-u p y x) * p.2 (y,x))) ↔
    x * exp ((x+y)/2 - u p x y) = x * exp (x - u p y x) := by
  have hr : exp x * (x+y) * (1 - x * E (-u p y x) * p.2 (y,x)) =
      y * (1 + x * F (x,y)) + x * exp (x - u p y x) := by
    rw [sub_eq_add_neg x,exp_add]
    linear_combination -exp x * x * E (-u p y x) * hx p y x
      - exp x * x * y * he.eq y x - y * weighted h x y + exp x * x * zE (-u p y x)
  rw [hr,mul_assoc x,he.eq,add_right_inj]

lemma solves_iff (h : Profile F) (p : Pair) :
    solves p ↔ A p.1 ∧ A p.2 ∧ Factor F p ∧ Shift (fun v => u p v.1 v.2) := by
  constructor
  · intro hp
    have he := factor_of_solves h hp
    have hu := (uA hp.1 hp.2.1).cont
    refine ⟨hp.1,hp.2.1,he,?_⟩
    intro x y
    refine off_point (g := fun a => u p y a) (h := fun a => u p a y + (a-y)/2)
      (hu.comp (continuous_const.prodMk continuous_id))
      ((hu.comp (continuous_id.prodMk continuous_const)).add
        ((continuous_id.sub continuous_const).div_const 2)) 0 ?_ x
    intro a ha
    have hs := (reduce_second h he a y).mp (hp.2.2 a y).2
    linarith only [exp_injective (mul_left_cancel₀ ha hs)]
  · rintro ⟨hf,hh,he,hs⟩
    refine ⟨hf,hh,fun x y => ⟨?_,(reduce_second h he x y).mpr ?_⟩⟩
    · rw [mul_assoc,he.eq,h.2,sub_sub_cancel]
    · have ht : u p y x = u p x y + (x-y)/2 := hs x y
      rw [ht,show x - (u p x y + (x-y)/2) = (x+y)/2 - u p x y by ring]

lemma anti_of_solves (hp : solves p) (x : ℝ) : u p x (-x) = -log (E x) := by
  have ht := (hp.2.2 x (-x)).1
  rw [add_neg_cancel,E0,div_one] at ht
  have ha := hx p x (-x)
  rw [add_neg_cancel,zero_mul] at ha
  have he : exp (-u p x (-x)) = E x := by
    linear_combination ht + E (-u p x (-x)) * ha - zE (-u p x (-x))
  rw [← he,log_exp,neg_neg]

end
end BarNatan.AnalyticPair
