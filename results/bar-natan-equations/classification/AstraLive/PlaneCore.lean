import AstraLive.ScalarE
import Mathlib.Tactic.FieldSimp

namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

abbrev P := ℝ × ℝ
abbrev Fn := P → ℝ
abbrev Pair := Fn × Fn
def A (g : Fn) := ∀ p, AnalyticAt ℝ g p
def admissible (K : Fn) := A K ∧ ∀ x y, K (x,y) = K (y,x)
def u (p : Pair) (x y : ℝ) := x * p.1 (x,y) + y * p.2 (x,y)
def q (p : Pair) (x y : ℝ) := p.2 (x,y) - p.1 (x,y)
def solves (p : Pair) := A p.1 ∧ A p.2 ∧ ∀ x y : ℝ,
  1 - y * E (-u p x y) * q p x y = E x / E (x+y) ∧
  y * (1 + x * E (-u p x y) * q p x y) + x * exp ((x+y)/2 - u p x y) =
    exp x * (x+y) * (1 - x * E (-u p y x) * p.2 (y,x))
def represents (K : Fn) (p : Pair) := ∀ x y, u p x y =
  -log (E ((x - y) / 2)) + (x + y) * K (x,y)
def balanced (p : Pair) := ∀ x y, p.2 (x,y) = p.1 (y,x) + 1/2
def parity (g : Fn) := ∀ x y, g (x,y) + g (-x,-y) = 2 * g (0,0)
def Profile (F : Fn) := A F ∧ ∀ x y, y * F (x,y) = 1 - E x / E (x+y)

lemma A.cont {g : Fn} (hg : A g) : Continuous g :=
  continuous_iff_continuousAt.mpr fun p => (hg p).continuousAt

lemma A.flip {g : Fn} (hg : A g) : A fun p => g (p.2,p.1) :=
  fun p => (hg (p.2,p.1)).comp₂ analyticAt_snd analyticAt_fst

lemma uA {p : Pair} (hf : A p.1) (hh : A p.2) : A fun v => u p v.1 v.2 :=
  fun v => (analyticAt_fst.mul (hf v)).add (analyticAt_snd.mul (hh v))

lemma qA {p : Pair} (hf : A p.1) (hh : A p.2) : A fun v => q p v.1 v.2 :=
  fun v => (hh v).sub (hf v)

lemma Dcont : Continuous D := continuous_iff_continuousAt.mpr fun z => (anaD z).continuousAt
lemma Econt : Continuous E := continuous_iff_continuousAt.mpr fun z => (anaE z).continuousAt

lemma off_point {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (a : ℝ) (he : ∀ x, x ≠ a → g x = h x) (x : ℝ) : g x = h x := by
  rcases eq_or_ne x a with rfl | hx
  · exact tendsto_nhds_unique_of_eventuallyEq
      (hg.continuousAt.continuousWithinAt (s := {x}ᶜ))
      (hh.continuousAt.continuousWithinAt (s := {x}ᶜ)) (eventually_nhdsWithin_of_forall he)
  · exact he x hx

lemma sum_cancel {g h : Fn} (hg : A g) (hh : A h)
    (he : ∀ x y, (x+y) * g (x,y) = (x+y) * h (x,y)) : g = h := by
  funext ⟨x,y⟩
  exact off_point (g := fun b => g (x,b)) (h := fun b => h (x,b))
    (hg.cont.comp (continuous_const.prodMk continuous_id))
    (hh.cont.comp (continuous_const.prodMk continuous_id))
    (-x) (fun b hb => mul_left_cancel₀ (by intro heq; apply hb; linarith : x+b ≠ 0) (he x b)) y

lemma fx (p : Pair) (x y : ℝ) : (x+y) * p.1 (x,y) = u p x y - y * q p x y := by
  unfold u q
  ring
lemma hx (p : Pair) (x y : ℝ) : (x+y) * p.2 (x,y) = u p x y + x * q p x y := by
  unfold u q
  ring

lemma DE_mul (x z : ℝ) : E (-z) * (x * D z) = x := by
  rw [mul_left_comm,mul_comm (E _),DE,mul_one]

lemma weighted {F : Fn} (hF : Profile F) (x y : ℝ) :
    1 + x * F (x,y) = exp x * (1 - x * F (y,x)) := by
  refine off_point (g := fun b => 1 + x * F (x,b)) (h := fun b => exp x * (1 - x * F (b,x)))
    (continuous_const.add (continuous_const.mul (hF.1.cont.comp (continuous_const.prodMk continuous_id))))
    (continuous_const.mul (continuous_const.sub
      (continuous_const.mul (hF.1.cont.comp (continuous_id.prodMk continuous_const))))) 0 ?_ y
  intro b hb
  rw [hF.2 b x, sub_sub_cancel]
  rw [add_comm b x]
  apply mul_left_cancel₀ hb
  rw [mul_add,mul_one,mul_left_comm b x, hF.2]
  field_simp [(Ep (x+b)).ne']
  linear_combination -(addE x b)

end
end BarNatan.AnalyticPair
