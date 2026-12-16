import AstraLive.YoungRuns1a.GSparse

namespace YoungRuns1a.Sparse
open YoungRuns Cubic

abbrev Jet := Cubic Sparse
abbrev Term := WaveTerm Jet
abbrev Pair := Cubic Jet

def lift (p : GJet.Term) : Term := p.map (Cubic.map encode)
noncomputable def pairSix (a b c d e f : Pair) := a*b*(1-c*d)⁻¹*(1-e*f)⁻¹

noncomputable def paired (p q : Term) : Pair :=
  pairSix (Cubic.scalar p.c) (q.c.map Cubic.scalar)
    (Cubic.scalar p.x) (q.x.map Cubic.scalar) (Cubic.scalar p.y) (q.y.map Cubic.scalar)

noncomputable def row (p : Term) (qs : List Term) :=
  qs.foldr (fun q s => (paired p q).d.d + s) 0

theorem pairSix_decode (a b c d e f : Pair) :
    let D := Cubic.map (Cubic.map decode)
    D (pairSix a b c d e f) = GJet.pairSix (D a) (D b) (D c) (D d) (D e) (D f) := by
  have h := decodes.up.up
  simp only [pairSix,GJet.pairSix,h.mul,h.sub,h.inv,h.one]

theorem paired_decode (p q : GJet.Term) :
    (paired (lift p) (lift q)).d.d.decode = (GJet.paired p q).d.d := by
  change ((paired (lift p) (lift q)).map (Cubic.map decode)).d.d = _
  unfold paired
  rw [pairSix_decode]
  have hv (r : GJet) : (scalar (r.map encode)).map (Cubic.map decode) = scalar r := by
    change Cubic.mk ((r.map encode).map decode) ((0:Jet).map decode)
      ((0:Jet).map decode) ((0:Jet).map decode) = _
    rw [decodes.up.zero]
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

end YoungRuns1a.Sparse
