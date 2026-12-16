import AstraLive.YoungRuns1a.GJetFormula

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

end YoungRuns

namespace YoungRuns1a.GJet
open YoungRuns

abbrev Term := WaveTerm GJet
abbrev PairJet := Cubic GJet

def poleP : GJet := Cubic.scalar ((1 + GExact.sqrtNeg3) * GExact.rat (1/2))
def poleN : GJet := Cubic.scalar ((1 - GExact.sqrtNeg3) * GExact.rat (1/2))

def part (v r : GJet) := t * D v * (1 - t*v*r) * (poleP-poleN)⁻¹

def fieldBlock (x y z : GJet) : List Term :=
  [⟨scale * regular x y z, x, z⁻¹⟩,
   ⟨-(scale * regular y x z), y, z⁻¹⟩,
   ⟨scale * termI x y z, inner x y, z⁻¹⟩,
   ⟨scale * termJ x y z, x, (outer y z)⁻¹⟩]

def errorBlock (x y z : GJet) : List Term :=
  let a := inner x y
  let b := inner y z
  let w := (outer y z)⁻¹
  let i := scale * termI x y z
  let j := scale * termJ x y z
  [⟨i * part z poleN, a, t*poleP⟩,
   ⟨-(i * part z poleP), a, t*poleN⟩,
   ⟨j * part b poleN, t*w*poleP, w⟩,
   ⟨-(j * part b poleP), t*w*poleN, w⟩]

def allTerms (f : GJet → GJet → GJet → List Term) :=
  f plus (num 1) minus ++ f (num 1) minus plus ++ f minus plus (num 1)

def leftTerms := (allTerms fieldBlock).map WaveTerm.swap
def cube : GJet := Cubic.variableJet * Cubic.variableJet * Cubic.variableJet

def adjustPart (r q : GJet) := cube * t * q * (poleP-poleN)⁻¹ * (1+(t*r)⁻¹)

def adjustTerms : List Term :=
  [⟨adjustPart poleP poleN, 0, t*poleP⟩,
   ⟨-(adjustPart poleN poleP), 0, t*poleN⟩,
   ⟨cube, 0, 0⟩]

def rightTerms := allTerms errorBlock ++ adjustTerms
def tailTerms := rightTerms.map WaveTerm.tail

noncomputable def pairSix (a b c d e f : PairJet) : PairJet :=
  a*b*(1-c*d)⁻¹*(1-e*f)⁻¹

noncomputable def paired (p q : Term) : PairJet :=
  pairSix (Cubic.scalar p.c) (q.c.map Cubic.scalar)
    (Cubic.scalar p.x) (q.x.map Cubic.scalar) (Cubic.scalar p.y) (q.y.map Cubic.scalar)

noncomputable def row (p : Term) (qs : List Term) :=
  qs.foldr (fun q s => (paired p q).d.d + s) 0

noncomputable def total (ps qs : List Term) := ps.foldr (fun p s => row p qs + s) 0

/-- Pairing with w, evaluated by taking the two coordinates directly. -/
def atMass (qs : List Term) : GJet :=
  qs.foldr (fun q s => t * q.c * (1+q.x) + s) 0

def pairValue : GExact :=
  ⟨⟨7081486044252843053966347 / 47574161565582343387500,
   -17029057620719039735302364 / 1248821741096536513921875⟩,0⟩

def normValue : GExact :=
  ⟨⟨-2413497957085192054305433900939002683335349 / 789754104996616591693567522238693376000000,
    4761280962510160239262196758335838383320297 / 15230972024934748554090230786031943680000000⟩,0⟩

end YoungRuns1a.GJet
