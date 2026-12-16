import AstraLive.CubicDivision
import AstraLive.HExact

/-! The finite expressions use only rational arithmetic and two quadratic
extensions. The angular variable z means exp(ix)-1. -/
namespace YoungRuns

abbrev HJet := Cubic HExact

namespace HJet
open Cubic

def num (r : ℚ) : HJet := scalar (HExact.rat r)
def t : HJet := scalar (HExact.r2 - 1)
def plus : HJet := num 1 + variableJet
def minus : HJet := plus⁻¹

def den (x : HJet) := num 1 + t*x - t*x*(t*x)
def energy (x y : HJet) := (t*x)*(den x)⁻¹ + (t*y)*(den y)⁻¹
def reflected (x y : HJet) :=
  let e := energy x y
  (num 1 - e) * (x*y*(t*t)-num 1) * (e*t)⁻¹ - x - y

def disc (x y : HJet) := reflected x y * reflected x y - num 4*x*y
def radical (x y : HJet) := rootLift HExact.r5 (disc x y)
def outer (x y : HJet) := (reflected x y - radical x y) * num (1/2)
def inner (x y : HJet) := (reflected x y + radical x y) * num (1/2)

def D (x : HJet) := x * (den x)⁻¹
def F (x y : HJet) := D x * (x - outer x y)
def C (x y : HJet) := D x * D y * (y - x) * (D (outer x y))⁻¹
def regular (x y z : HJet) := F x y * F x z * F y z
def termI (x y z : HJet) := C x y * F x z * F y z
def termJ (x y z : HJet) := F x y * F x z * C y z
def group (x y z : HJet) := regular x y z - regular y x z + termI x y z + termJ x y z

def scale : HJet :=
  let a := F (num 1) (num 1)
  (a*a*a)⁻¹

def origin : HJet :=
  scale * (group plus (num 1) minus + group (num 1) minus plus + group minus plus (num 1))

def originValue : HExact :=
  ⟨⟨2207/270,266/45⟩,⟨-20467/6750,-1453/675⟩⟩

end HJet
end YoungRuns
