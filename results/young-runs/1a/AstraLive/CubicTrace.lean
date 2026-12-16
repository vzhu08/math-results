import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! Certificates for truncation through degree three. Functions are
compared only as germs. Every discarded tail is divisible by the fourth
power with a coefficient continuous at zero. -/
namespace YoungRuns
open Filter Topology

structure Cubic (K : Type) where
  a : K
  b : K
  c : K
  d : K
  deriving DecidableEq

namespace Cubic
variable {K : Type}

def scalar [Zero K] (x : K) : Cubic K := ⟨x,0,0,0⟩
def variableJet [Zero K] [One K] : Cubic K := ⟨0,1,0,0⟩

instance [Add K] : Add (Cubic K) := ⟨fun x y =>
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩

instance [Sub K] : Sub (Cubic K) := ⟨fun x y =>
  ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩⟩

instance [Add K] [Mul K] : Mul (Cubic K) := ⟨fun x y =>
  ⟨x.a*y.a, x.a*y.b+x.b*y.a, x.a*y.c+x.b*y.b+x.c*y.a,
    x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩⟩

instance [Add K] [Mul K] [Neg K] [Inv K] : Inv (Cubic K) := ⟨fun x =>
  let a := x.a⁻¹
  let b := -(x.b*a)*a
  let c := -(x.b*b+x.c*a)*a
  let d := -(x.b*c+x.c*b+x.d*a)*a
  ⟨a,b,c,d⟩⟩

noncomputable section
def eval (p : Cubic ℂ) (z : ℂ) := p.a + p.b*z + p.c*z^2 + p.d*z^3

@[simp] theorem at_zero (p : Cubic ℂ) : p.eval 0 = p.a := by simp [eval]

theorem eval_cont (p : Cubic ℂ) : Continuous p.eval := by unfold eval; fun_prop

def Tracks (p : Cubic ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ r : ℂ → ℂ, ContinuousAt r 0 ∧ ∀ᶠ z in 𝓝 0, f z = p.eval z + z^4 * r z

namespace Tracks
variable {p q : Cubic ℂ} {f g : ℂ → ℂ}

theorem value (h : p.Tracks f) : f 0 = p.a := by
  obtain ⟨r,_,he⟩ := h
  simpa using he.self_of_nhds

theorem cont (h : p.Tracks f) : ContinuousAt f 0 := by
  obtain ⟨r,hr,he⟩ := h
  exact ((eval_cont p).continuousAt.add ((continuousAt_id.pow 4).mul hr)).congr
    (EventuallyEq.symm he)

theorem const (x : ℂ) : (scalar x).Tracks (fun _ => x) :=
  ⟨fun _ => 0, continuousAt_const, Eventually.of_forall fun _ => by simp [scalar,eval]⟩

theorem input : variableJet.Tracks (fun z => z) :=
  ⟨fun _ => 0, continuousAt_const, Eventually.of_forall fun _ => by simp [variableJet,eval]⟩

theorem add (hf : p.Tracks f) (hg : q.Tracks g) : (p+q).Tracks (fun z => f z + g z) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.add hs,?_⟩
  filter_upwards [hf,hg] with z hf hg
  rw [hf,hg]
  change _ = p.a+q.a + (p.b+q.b)*z + (p.c+q.c)*z^2 + (p.d+q.d)*z^3 + z^4*(r z+s z)
  unfold eval
  ring

theorem sub (hf : p.Tracks f) (hg : q.Tracks g) : (p-q).Tracks (fun z => f z - g z) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  refine ⟨_,hr.sub hs,?_⟩
  filter_upwards [hf,hg] with z hf hg
  rw [hf,hg]
  change _ = p.a-q.a + (p.b-q.b)*z + (p.c-q.c)*z^2 + (p.d-q.d)*z^3 + z^4*(r z-s z)
  unfold eval
  ring

def overflow (p q : Cubic ℂ) (z : ℂ) :=
  (p.b*q.d+p.c*q.c+p.d*q.b) + (p.c*q.d+p.d*q.c)*z + p.d*q.d*z^2

theorem eval_mul (p q : Cubic ℂ) (z : ℂ) :
    p.eval z * q.eval z = (p*q).eval z + z^4 * overflow p q z := by
  unfold eval overflow
  rw [show p*q = ⟨p.a*q.a,p.a*q.b+p.b*q.a,p.a*q.c+p.b*q.b+p.c*q.a,
    p.a*q.d+p.b*q.c+p.c*q.b+p.d*q.a⟩ from rfl]
  dsimp only
  ring

theorem mul (hf : p.Tracks f) (hg : q.Tracks g) : (p*q).Tracks (fun z => f z * g z) := by
  have hc := hf.cont
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  have ho : ContinuousAt (overflow p q) 0 := by unfold overflow; fun_prop
  refine ⟨fun z => overflow p q z + r z * q.eval z + f z * s z,
    (ho.add (hr.mul (eval_cont q).continuousAt)).add (hc.mul hs),?_⟩
  filter_upwards [hf,hg] with z hf hg
  rw [hg, mul_add, hf, add_mul, eval_mul]
  ring

end Tracks
end
end Cubic
end YoungRuns
