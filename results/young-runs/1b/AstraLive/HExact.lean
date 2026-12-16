import Mathlib.Analysis.Complex.Basic

/-! Concrete arithmetic for the real biquadratic coefficients of H.
The two nested pairs represent a + b√2 and u + v√5, respectively. -/
namespace YoungRuns

structure QTwo where
  a : ℚ
  b : ℚ
  deriving DecidableEq

namespace QTwo

def rat (a : ℚ) : QTwo := ⟨a,0⟩

instance : Zero QTwo := ⟨rat 0⟩
instance : One QTwo := ⟨rat 1⟩
instance : Neg QTwo := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Add QTwo := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub QTwo := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul QTwo := ⟨fun x y => ⟨x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩
instance : Inv QTwo := ⟨fun x =>
  let c := (x.a*x.a-2*x.b*x.b)⁻¹
  ⟨x.a*c,-x.b*c⟩⟩

end QTwo

structure HExact where
  a : QTwo
  b : QTwo
  deriving DecidableEq

namespace HExact

def rat (a : ℚ) : HExact := ⟨QTwo.rat a,0⟩
def r2 : HExact := ⟨⟨0,1⟩,0⟩
def r5 : HExact := ⟨0,1⟩

instance : Zero HExact := ⟨rat 0⟩
instance : One HExact := ⟨rat 1⟩
instance : Neg HExact := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Add HExact := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub HExact := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul HExact := ⟨fun x y =>
  ⟨x.a*y.a+QTwo.rat 5*(x.b*y.b),x.a*y.b+x.b*y.a⟩⟩
instance : Inv HExact := ⟨fun x =>
  let c := (x.a*x.a-QTwo.rat 5*(x.b*x.b))⁻¹
  ⟨x.a*c,-x.b*c⟩⟩

end HExact
end YoungRuns
