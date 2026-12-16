import AstraLive.YoungRuns1a.GJetTerms

/-! Four integer numerators with a shared positive denominator.
Addition and multiplication avoid 16 rational reductions per product. -/
namespace YoungRuns1a
open YoungRuns

structure Bulk where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℕ
  pos : 0 < e

namespace Bulk

def encode (x : GExact) : Bulk :=
  let a := x.a.a
  let b := x.a.b
  let c := x.b.a
  let d := x.b.b
  ⟨a.num*b.den*c.den*d.den,b.num*a.den*c.den*d.den,
   c.num*a.den*b.den*d.den,d.num*a.den*b.den*c.den,a.den*b.den*c.den*d.den,
   Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos) d.den_pos⟩

def decode (x : Bulk) : GExact :=
  ⟨⟨x.a/x.e,x.b/x.e⟩,⟨x.c/x.e,x.d/x.e⟩⟩

instance : Zero Bulk := ⟨⟨0,0,0,0,1,Nat.zero_lt_one⟩⟩
instance : One Bulk := ⟨⟨1,0,0,0,1,Nat.zero_lt_one⟩⟩
instance : Neg Bulk := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d,x.e,x.pos⟩⟩
instance : Add Bulk := ⟨fun x y =>
  ⟨x.a*y.e+y.a*x.e,x.b*y.e+y.b*x.e,x.c*y.e+y.c*x.e,x.d*y.e+y.d*x.e,
    x.e*y.e,Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Bulk := ⟨fun x y => x + -y⟩
instance : Mul Bulk := ⟨fun x y =>
  ⟨x.a*y.a+105*x.b*y.b+(-3)*(x.c*y.c+105*x.d*y.d),
    x.a*y.b+x.b*y.a+(-3)*(x.c*y.d+x.d*y.c),
    x.a*y.c+x.c*y.a+105*(x.b*y.d+x.d*y.b),
    x.a*y.d+x.d*y.a+x.b*y.c+x.c*y.b,
    x.e*y.e,Nat.mul_pos x.pos y.pos⟩⟩
instance : Inv Bulk := ⟨fun x => encode x.decode⁻¹⟩

abbrev Jet := Cubic Bulk
abbrev Term := WaveTerm Jet
abbrev Pair := Cubic Jet

def lift (p : GJet.Term) : Term := p.map (Cubic.map encode)
noncomputable def pairSix (a b c d e f : Pair) := a*b*(1-c*d)⁻¹*(1-e*f)⁻¹

noncomputable def paired (p q : Term) : Pair :=
  pairSix (Cubic.scalar p.c) (q.c.map Cubic.scalar)
    (Cubic.scalar p.x) (q.x.map Cubic.scalar) (Cubic.scalar p.y) (q.y.map Cubic.scalar)

noncomputable def row (p : Term) (qs : List Term) :=
  qs.foldr (fun q s => (paired p q).d.d + s) 0

end Bulk
end YoungRuns1a
