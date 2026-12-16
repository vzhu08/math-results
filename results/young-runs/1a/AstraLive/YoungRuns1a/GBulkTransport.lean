import AstraLive.YoungRuns1a.GBulkSound
import AstraLive.YoungRuns1a.GJetTracks

/-! Transport exact arithmetic twice, once per cubic variable. -/
namespace YoungRuns1a.Bulk
open YoungRuns
open Cubic

section
variable {K L : Type} [Zero K] [One K] [Add K] [Sub K] [Neg K] [Mul K] [Inv K]
    [Zero L] [One L] [Add L] [Sub L] [Neg L] [Mul L] [Inv L]

structure Preserves (f : K → L) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  add : ∀ x y, f (x+y) = f x + f y
  sub : ∀ x y, f (x-y) = f x - f y
  neg : ∀ x, f (-x) = -(f x)
  mul : ∀ x y, f (x*y) = f x * f y
  inv : ∀ x, f x⁻¹ = (f x)⁻¹

theorem Preserves.up {f : K → L} (h : Preserves f) :
    Preserves (Cubic.map f) := by
  constructor
  · change Cubic.mk (f 0) (f 0) (f 0) (f 0) = _
    rw [h.zero]; rfl
  · change Cubic.mk (f 1) (f 0) (f 0) (f 0) = _
    rw [h.one,h.zero]; rfl
  · intro x y
    change Cubic.mk (f (x.a+y.a)) (f (x.b+y.b)) (f (x.c+y.c)) (f (x.d+y.d)) = _
    simp only [h.add]; rfl
  · intro x y
    change Cubic.mk (f (x.a-y.a)) (f (x.b-y.b)) (f (x.c-y.c)) (f (x.d-y.d)) = _
    simp only [h.sub]; rfl
  · intro x
    change Cubic.mk (f (-x.a)) (f (-x.b)) (f (-x.c)) (f (-x.d)) = _
    simp only [h.neg]; rfl
  · intro x y
    change Cubic.mk (f (x.a*y.a)) (f (x.a*y.b+x.b*y.a))
      (f (x.a*y.c+x.b*y.b+x.c*y.a)) (f (x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a)) = _
    simp only [h.add,h.mul]; rfl
  · intro x
    rw [GJet.cubic_inv, GJet.cubic_inv (x.map f)]
    simp only [Cubic.map,h.add,h.mul,h.neg,h.inv]

end

theorem preserves : Preserves decode :=
  ⟨decode_zero,decode_one,decode_add,decode_sub,decode_neg,decode_mul,decode_inv⟩

theorem pairSix_decode (a b c d e f : Pair) :
    let D := Cubic.map (Cubic.map decode)
    D (pairSix a b c d e f) = GJet.pairSix (D a) (D b) (D c) (D d) (D e) (D f) := by
  have h := preserves.up.up
  simp only [pairSix,GJet.pairSix,h.mul,h.sub,h.inv,h.one]

theorem paired_decode (p q : GJet.Term) :
    (paired (lift p) (lift q)).d.d.decode = (GJet.paired p q).d.d := by
  change ((paired (lift p) (lift q)).map (Cubic.map decode)).d.d = _
  unfold paired
  rw [pairSix_decode]
  have hv (r : GJet) : (scalar (r.map encode)).map (Cubic.map decode) = scalar r := by
    change Cubic.mk ((r.map encode).map decode) ((0:Jet).map decode)
      ((0:Jet).map decode) ((0:Jet).map decode) = _
    rw [preserves.up.zero]
    simp only [Cubic.map, decode_encode]
    rfl
  have hw (r : GJet) :
      ((r.map encode).map scalar).map (Cubic.map decode) = r.map scalar := by
    simp only [Cubic.map, scalar, decode_encode, decode_zero]
  simp only [lift, WaveTerm.map, hv, hw, GJet.paired]

theorem row_decode (p : GJet.Term) (qs : List GJet.Term) :
    (row (lift p) (qs.map lift)).decode = GJet.row p qs := by
  induction qs with
  | nil => exact decode_zero
  | cons q qs ih =>
    change decode ((paired (lift p) (lift q)).d.d + row (lift p) (qs.map lift)) =
      (GJet.paired p q).d.d + GJet.row p qs
    rw [decode_add, paired_decode, ih]

end YoungRuns1a.Bulk
