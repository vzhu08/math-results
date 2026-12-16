import AstraLive.CubicDivision
import AstraLive.YoungRuns1a.GExact

/-! The finite expressions use only rational arithmetic and two quadratic
extensions. The angular variable z means exp(2πix)-1. -/
namespace YoungRuns1a
open YoungRuns

abbrev GJet := Cubic GExact

namespace GJet
open Cubic

def num (r : ℚ) : GJet := scalar (GExact.rat r)
def t : GJet := num (1/2)
def plus : GJet := num 1 + variableJet
def minus : GJet := plus⁻¹

def den (x : GJet) := num 1 - t*x + t*x*(t*x)
def energy (x y : GJet) := (t*x)*(t*x)*(den x)⁻¹ + (t*y)*(t*y)*(den y)⁻¹
def reflected (x y : GJet) :=
  let e := energy x y
  (e + x*y*(t*t)*(e-num 1)) * (t*(e-num 1))⁻¹ - x - y

def disc (x y : GJet) := reflected x y * reflected x y - num 4*x*y
def radical (x y : GJet) := rootLift (GExact.sqrt105 * GExact.rat (1/2)) (disc x y)
def outer (x y : GJet) := (reflected x y - radical x y) * num (1/2)
def inner (x y : GJet) := (reflected x y + radical x y) * num (1/2)

def D (x : GJet) := x * (den x)⁻¹
def F (x y : GJet) := D x * (x - outer x y)
def C (x y : GJet) := D x * D y * (y - x) * (D (outer x y))⁻¹
def regular (x y z : GJet) := F x y * F x z * F y z
def termI (x y z : GJet) := C x y * F x z * F y z
def termJ (x y z : GJet) := F x y * F x z * C y z
def group (x y z : GJet) := regular x y z - regular y x z + termI x y z + termJ x y z

def scale : GJet :=
  let a := F (num 1) (num 1)
  (a*a*a)⁻¹

def origin : GJet :=
  scale * (group plus (num 1) minus + group (num 1) minus plus + group minus plus (num 1))

def originValue : GExact :=
  ⟨⟨2431/30+1/2,-394273/55125⟩,0⟩

end GJet
end YoungRuns1a
