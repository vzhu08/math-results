import AstraLive.YoungRuns1a.GJetTracks
import AstraLive.YoungRuns1a.GJetTerms

/-! Track a cubic whose four coefficients vary with an independent
complex parameter. This separates the two coefficient extractions. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open Cubic

def Germ (p : GJet) (f : ℂ → ℂ) := (evalJet p).Tracks f

namespace Germ
variable {p q : GJet} {f g : ℂ → ℂ}

theorem constant (x : GExact) : Germ (scalar x) (fun _ => x.val) :=
  (Match.const x).trace

theorem zero : Germ 0 (fun _ => 0) := by simpa using! constant 0
theorem one : Germ 1 (fun _ => 1) := by simpa using! constant 1

theorem add (h : Germ p f) (k : Germ q g) : Germ (p+q) (fun z => f z + g z) := by
  rw [Germ,eval_add]
  exact Tracks.add h k

theorem sub (h : Germ p f) (k : Germ q g) : Germ (p-q) (fun z => f z - g z) := by
  rw [Germ,eval_sub]
  exact Tracks.sub h k

theorem neg (h : Germ p f) : Germ (-p) (fun z => -f z) := by
  have he : evalJet (-p) = evalJet 0 - evalJet p := by
    change Cubic.mk (-p.a).val (-p.b).val (-p.c).val (-p.d).val =
      Cubic.mk ((0 : GExact).val-p.a.val) ((0 : GExact).val-p.b.val)
        ((0 : GExact).val-p.c.val) ((0 : GExact).val-p.d.val)
    simp
  rw [Germ,he]
  simpa only [zero_sub] using Tracks.sub zero h

theorem mul (h : Germ p f) (k : Germ q g) : Germ (p*q) (fun z => f z * g z) := by
  rw [Germ,eval_mul]
  exact Tracks.mul h k

theorem inv (h : Germ p f) (hn : f 0 ≠ 0) : Germ p⁻¹ (fun z => (f z)⁻¹) := by
  rw [Germ,eval_inv]
  exact Tracks.inv h (by rw [← Tracks.value h]; exact hn)

end Germ

structure Family (p : PairJet) (f : ℂ → Cubic ℂ) : Prop where
  a : Germ p.a (fun z => (f z).a)
  b : Germ p.b (fun z => (f z).b)
  c : Germ p.c (fun z => (f z).c)
  d : Germ p.d (fun z => (f z).d)

namespace Family
variable {p q : PairJet} {f g : ℂ → Cubic ℂ}

theorem outer {x : GJet} {u : ℂ → ℂ} (h : Germ x u) :
    Family (scalar x) (fun z => scalar (u z)) :=
  ⟨h,Germ.zero,Germ.zero,Germ.zero⟩

theorem inner (x : GJet) : Family (x.map scalar) (fun _ => evalJet x) :=
  ⟨Germ.constant _,Germ.constant _,Germ.constant _,Germ.constant _⟩

theorem one : Family 1 (fun _ => 1) := outer Germ.one

theorem sub (h : Family p f) (k : Family q g) : Family (p-q) (fun z => f z - g z) :=
  ⟨h.a.sub k.a,h.b.sub k.b,h.c.sub k.c,h.d.sub k.d⟩

theorem add (h : Family p f) (k : Family q g) : Family (p+q) (fun z => f z + g z) :=
  ⟨h.a.add k.a,h.b.add k.b,h.c.add k.c,h.d.add k.d⟩

theorem mul (h : Family p f) (k : Family q g) : Family (p*q) (fun z => f z * g z) :=
  ⟨h.a.mul k.a,(h.a.mul k.b).add (h.b.mul k.a),
    ((h.a.mul k.c).add (h.b.mul k.b)).add (h.c.mul k.a),
    (((h.a.mul k.d).add (h.b.mul k.c)).add (h.c.mul k.b)).add (h.d.mul k.a)⟩

theorem inv (h : Family p f) (hn : (f 0).a ≠ 0) : Family p⁻¹ (fun z => (f z)⁻¹) := by
  have ha := h.a.inv hn
  have hb := (h.b.mul ha).neg.mul ha
  have hc := ((h.b.mul hb).add (h.c.mul ha)).neg.mul ha
  have hd := (((h.b.mul hc).add (h.c.mul hb)).add (h.d.mul ha)).neg.mul ha
  exact ⟨ha,hb,hc,hd⟩

end Family
end YoungRuns1a.GJet
