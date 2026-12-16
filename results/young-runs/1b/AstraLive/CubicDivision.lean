import AstraLive.CubicTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace YoungRuns.Cubic
open Filter Topology

def rootLift {K : Type} [Add K] [Mul K] [Sub K] [Inv K] (a : K) (p : Cubic K) : Cubic K :=
  let v := (a+a)⁻¹
  let b := p.b*v
  let c := (p.c-b*b)*v
  let d := (p.d-(b*c+c*b))*v
  ⟨a,b,c,d⟩

noncomputable section
variable {p q : Cubic ℂ} {f g : ℂ → ℂ}

private theorem mul_aux (h : p.a ≠ 0) (a b c d : ℂ) (he : a = p.a⁻¹)
    (hb : b = -(p.b*a)*a) (hc : c = -(p.b*b+p.c*a)*a)
    (hd : d = -(p.b*c+p.c*b+p.d*a)*a) : p * ⟨a,b,c,d⟩ = scalar 1 := by
  change Cubic.mk (p.a*a) (p.a*b+p.b*a) (p.a*c+p.b*b+p.c*a)
    (p.a*d+p.b*c+p.c*b+p.d*a) = ⟨1,0,0,0⟩
  congr 1
  · rw [he, mul_inv_cancel₀ h]
  · rw [hb, he]; field_simp; ring
  · rw [hc, he]; field_simp; ring
  · rw [hd, he]; field_simp; ring

theorem mul_inverse (h : p.a ≠ 0) : p * p⁻¹ = scalar 1 :=
  mul_aux h (p⁻¹).a (p⁻¹).b (p⁻¹).c (p⁻¹).d rfl rfl rfl rfl

private theorem lift_aux {a : ℂ} (h : a+a ≠ 0) (he : a*a = p.a) (b c d : ℂ)
    (hb : b = p.b*(a+a)⁻¹) (hc : c = (p.c-b*b)*(a+a)⁻¹)
    (hd : d = (p.d-(b*c+c*b))*(a+a)⁻¹) :
    Cubic.mk a b c d * Cubic.mk a b c d = p := by
  change Cubic.mk (a*a) (a*b+b*a) (a*c+b*b+c*a) (a*d+b*c+c*b+d*a) =
    ⟨p.a,p.b,p.c,p.d⟩
  congr 1
  · rw [show a*b+b*a = b*(a+a) by ring, hb, inv_mul_cancel_right₀ h]
  · rw [show a*c+b*b+c*a = c*(a+a) + b*b by ring, hc, inv_mul_cancel_right₀ h,
      sub_add_cancel]
  · rw [show a*d+b*c+c*b+d*a = d*(a+a) + (b*c+c*b) by ring, hd,
      inv_mul_cancel_right₀ h, sub_add_cancel]

theorem lift_square {a : ℂ} (h : a+a ≠ 0) (he : a*a = p.a) :
    rootLift a p * rootLift a p = p :=
  lift_aux h he (rootLift a p).b (rootLift a p).c (rootLift a p).d rfl rfl rfl

namespace Tracks

theorem inv (hf : p.Tracks f) (h : p.a ≠ 0) : (p⁻¹).Tracks (fun z => (f z)⁻¹) := by
  have hc := hf.cont
  have hn : f 0 ≠ 0 := hf.value ▸ h
  obtain ⟨r, hr, he⟩ := hf
  have ho : ContinuousAt (overflow p p⁻¹) 0 := by unfold overflow; fun_prop
  refine ⟨fun z => -(overflow p p⁻¹ z + r z * (p⁻¹).eval z) / f z,
    (ho.add (hr.mul (eval_cont _).continuousAt)).neg.div hc hn,?_⟩
  filter_upwards [he, hc.eventually_ne hn] with z hz hn
  have hi : f z * (p⁻¹).eval z = 1 + z^4 * (overflow p p⁻¹ z + r z * (p⁻¹).eval z) := by
    rw [hz, add_mul, eval_mul, mul_inverse h]
    simp [eval,scalar]
    ring
  field_simp
  linear_combination -hi

theorem root {a : ℂ} (hg : p.Tracks g) (hc : ContinuousAt f 0)
    (ha : f 0 = a) (hn : a+a ≠ 0) (hs : ∀ᶠ z in 𝓝 0, f z * f z = g z) :
    (rootLift a p).Tracks f := by
  let q := rootLift a p
  have he : q*q = p := lift_square hn (by rw [← ha, hs.self_of_nhds, hg.value])
  have h₀ : f 0 + q.eval 0 ≠ 0 := by rw [ha, at_zero]; exact hn
  have hh := hc.add (eval_cont q).continuousAt
  obtain ⟨r,hr,hg⟩ := hg
  have ho : ContinuousAt (overflow q q) 0 := by unfold overflow; fun_prop
  refine ⟨fun z => (r z - overflow q q z) / (f z + q.eval z), (hr.sub ho).div hh h₀,?_⟩
  filter_upwards [hg,hs,hh.eventually_ne h₀] with z hz hs h
  have hi := eval_mul q q z
  rw [he] at hi
  change f z + q.eval z ≠ 0 at h
  change f z = q.eval z + _
  field_simp
  linear_combination hs + hz - hi

end Tracks
end
end YoungRuns.Cubic
