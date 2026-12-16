import AstraLive.HJetFormula

/-! A term denotes c * x^i * y^j. Double truncation pairs two columns
by extracting the two independent cubic coefficients. -/
namespace YoungRuns

namespace Cubic
variable {K : Type}

instance [Zero K] : Zero (Cubic K) := ⟨scalar 0⟩
instance [Zero K] [One K] : One (Cubic K) := ⟨scalar 1⟩
instance [Neg K] : Neg (Cubic K) := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d⟩⟩

def map {L : Type} (m : K → L) (p : Cubic K) : Cubic L :=
  ⟨m p.a,m p.b,m p.c,m p.d⟩

end Cubic

structure WaveTerm (K : Type) where
  c : K
  x : K
  y : K

namespace WaveTerm
variable {K : Type}

def swap (p : WaveTerm K) : WaveTerm K := ⟨p.c,p.y,p.x⟩

def tail [Mul K] [One K] [Sub K] [Inv K] (p : WaveTerm K) : WaveTerm K :=
  ⟨p.c * (1-p.x)⁻¹,p.x,p.y⟩

def map {L : Type} (f : K → L) (p : WaveTerm K) : WaveTerm L :=
  ⟨f p.c,f p.x,f p.y⟩

def pair [Mul K] [One K] [Sub K] [Inv K] (p q : WaveTerm K) :=
  p.c * q.c * (1-p.x*q.x)⁻¹ * (1-p.y*q.y)⁻¹

end WaveTerm

namespace HJet

abbrev Term := WaveTerm HJet
abbrev PairJet := Cubic HJet

def poleP : HJet := Cubic.scalar ((HExact.r5 - 1) * HExact.rat (1/2))
def poleN : HJet := Cubic.scalar ((-HExact.r5 - 1) * HExact.rat (1/2))

def part (v r : HJet) := t * D v * (r + t*v) * (poleP-poleN)⁻¹

def fieldBlock (x y z : HJet) : List Term :=
  [⟨scale * regular x y z, x, z⁻¹⟩,
   ⟨-(scale * regular y x z), y, z⁻¹⟩,
   ⟨scale * termI x y z, inner x y, z⁻¹⟩,
   ⟨scale * termJ x y z, x, (outer y z)⁻¹⟩]

def errorBlock (x y z : HJet) : List Term :=
  let a := inner x y
  let b := inner y z
  let w := (outer y z)⁻¹
  let i := scale * termI x y z
  let j := scale * termJ x y z
  [⟨i * part z poleP, a, t*poleP⟩,
   ⟨-(i * part z poleN), a, t*poleN⟩,
   ⟨j * part b poleP, t*w*poleP, w⟩,
   ⟨-(j * part b poleN), t*w*poleN, w⟩]

def allTerms (f : HJet → HJet → HJet → List Term) :=
  f plus (num 1) minus ++ f (num 1) minus plus ++ f minus plus (num 1)

def leftTerms := (allTerms fieldBlock).map WaveTerm.swap
def rightTerms := allTerms errorBlock
def tailTerms := rightTerms.map WaveTerm.tail

noncomputable def pairSix (a b c d e f : PairJet) : PairJet :=
  a*b*(1-c*d)⁻¹*(1-e*f)⁻¹

noncomputable def paired (p q : Term) : PairJet :=
  pairSix (Cubic.scalar p.c) (q.c.map Cubic.scalar)
    (Cubic.scalar p.x) (q.x.map Cubic.scalar) (Cubic.scalar p.y) (q.y.map Cubic.scalar)

noncomputable def row (p : Term) (qs : List Term) :=
  qs.foldr (fun q s => (paired p q).d.d + s) 0

noncomputable def total (ps qs : List Term) := ps.foldr (fun p s => row p qs + s) 0

def pairValue : HExact := ⟨⟨691530396997/40040325000,0⟩,⟨0,-271027196539/50050406250⟩⟩

def normValue : HExact :=
  ⟨⟨378256658868744163/5261875285680000,-34819408217/5904900000⟩,
    ⟨44049022921/11809800000,-747509641811842553/32886720535500000⟩⟩

end HJet
end YoungRuns
