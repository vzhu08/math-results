import AstraLive.HJetFormula
import AstraLive.HExactValue

/-! Interpret a certificate in the biquadratic field as a germ over ℂ. -/
noncomputable section
namespace YoungRuns.HJet
open Cubic

def evalJet (p : HJet) : Cubic ℂ := ⟨p.a.val,p.b.val,p.c.val,p.d.val⟩

theorem eval_scalar (x : HExact) : evalJet (scalar x) = scalar x.val := by
  simp [evalJet,scalar]

theorem eval_input : evalJet variableJet = variableJet := by simp [evalJet,variableJet]

theorem eval_add (p q : HJet) : evalJet (p+q) = evalJet p + evalJet q := by
  change Cubic.mk (p.a+q.a).val (p.b+q.b).val (p.c+q.c).val (p.d+q.d).val = _
  simp only [HExact.val_add]
  rfl

theorem eval_sub (p q : HJet) : evalJet (p-q) = evalJet p - evalJet q := by
  change Cubic.mk (p.a-q.a).val (p.b-q.b).val (p.c-q.c).val (p.d-q.d).val = _
  simp only [HExact.val_sub]
  rfl

theorem eval_mul (p q : HJet) : evalJet (p*q) = evalJet p * evalJet q := by
  change Cubic.mk (p.a*q.a).val (p.a*q.b+p.b*q.a).val (p.a*q.c+p.b*q.b+p.c*q.a).val
    (p.a*q.d+p.b*q.c+p.c*q.b+p.d*q.a).val = _
  simp only [HExact.val_add,HExact.val_mul]
  rfl

theorem cubic_inv {K : Type} [Neg K] [Add K] [Mul K] [Inv K] (p : Cubic K) :
    p⁻¹ =
    let a := p.a⁻¹
    let b := -(p.b*a)*a
    let c := -(p.b*b+p.c*a)*a
    let d := -(p.b*c+p.c*b+p.d*a)*a
    Cubic.mk a b c d := rfl

theorem eval_inv (p : HJet) : evalJet p⁻¹ = (evalJet p)⁻¹ := by
  rw [cubic_inv, cubic_inv (evalJet p)]
  simp only [evalJet,HExact.val_mul,HExact.val_add,HExact.val_neg,HExact.val_inv]

theorem eval_root (a : HExact) (p : HJet) :
    evalJet (rootLift a p) = rootLift a.val (evalJet p) := by
  simp only [evalJet,rootLift,HExact.val_mul,HExact.val_add,HExact.val_sub,HExact.val_inv]

structure Match (p : HJet) (f : ℂ → ℂ) (a : ℂ) : Prop where
  trace : (evalJet p).Tracks f
  at_zero : f 0 = a

namespace Match
variable {p q : HJet} {f g : ℂ → ℂ} {a b : ℂ}

theorem const (x : HExact) : Match (scalar x) (fun _ => x.val) x.val :=
  ⟨by rw [eval_scalar]; exact Tracks.const _,rfl⟩

theorem number (x : ℚ) : Match (num x) (fun _ => (x:ℂ)) x := by
  simpa only [HExact.val_rat,num] using const (HExact.rat x)

theorem input : Match variableJet (fun z => z) 0 :=
  ⟨by rw [eval_input]; exact Tracks.input,rfl⟩

theorem add (h : Match p f a) (k : Match q g b) :
    Match (p+q) (fun z => f z + g z) (a+b) :=
  ⟨by rw [eval_add]; exact h.trace.add k.trace,congrArg₂ (· + ·) h.at_zero k.at_zero⟩

theorem sub (h : Match p f a) (k : Match q g b) :
    Match (p-q) (fun z => f z - g z) (a-b) :=
  ⟨by rw [eval_sub]; exact h.trace.sub k.trace,congrArg₂ (· - ·) h.at_zero k.at_zero⟩

theorem mul (h : Match p f a) (k : Match q g b) :
    Match (p*q) (fun z => f z * g z) (a*b) :=
  ⟨by rw [eval_mul]; exact h.trace.mul k.trace,congrArg₂ (· * ·) h.at_zero k.at_zero⟩

theorem inv (h : Match p f a) (ha : a ≠ 0) :
    Match p⁻¹ (fun z => (f z)⁻¹) a⁻¹ := by
  refine ⟨?_,congrArg (·⁻¹) h.at_zero⟩
  rw [eval_inv]
  exact h.trace.inv (by rw [← h.trace.value,h.at_zero]; exact ha)

theorem div (h : Match p f a) (k : Match q g b) (hb : b ≠ 0) :
    Match (p*q⁻¹) (fun z => f z / g z) (a/b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv hb)

end Match
end YoungRuns.HJet
