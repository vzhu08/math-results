import Mathlib.Analysis.Complex.Basic

/-! Arithmetic in ℚ(√105, √(-3)), adapted from lean1b HExact. -/
namespace YoungRuns1a

structure Q105 where
  a : ℚ
  b : ℚ
  deriving DecidableEq

namespace Q105

def rat (a : ℚ) : Q105 := ⟨a,0⟩

instance : Zero Q105 := ⟨rat 0⟩
instance : One Q105 := ⟨rat 1⟩
instance : Neg Q105 := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Add Q105 := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub Q105 := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul Q105 := ⟨fun x y => ⟨x.a*y.a+105*x.b*y.b,x.a*y.b+x.b*y.a⟩⟩
instance : Inv Q105 := ⟨fun x =>
  let c := (x.a*x.a-105*x.b*x.b)⁻¹
  ⟨x.a*c,-x.b*c⟩⟩

end Q105

structure GExact where
  a : Q105
  b : Q105
  deriving DecidableEq

namespace GExact

def rat (a : ℚ) : GExact := ⟨Q105.rat a,0⟩
def sqrt105 : GExact := ⟨⟨0,1⟩,0⟩
def sqrtNeg3 : GExact := ⟨0,1⟩

instance : Zero GExact := ⟨rat 0⟩
instance : One GExact := ⟨rat 1⟩
instance : Neg GExact := ⟨fun x => ⟨-x.a,-x.b⟩⟩
instance : Add GExact := ⟨fun x y => ⟨x.a+y.a,x.b+y.b⟩⟩
instance : Sub GExact := ⟨fun x y => ⟨x.a-y.a,x.b-y.b⟩⟩
instance : Mul GExact := ⟨fun x y =>
  ⟨x.a*y.a+Q105.rat (-3)*(x.b*y.b),x.a*y.b+x.b*y.a⟩⟩
instance : Inv GExact := ⟨fun x =>
  let c := (x.a*x.a-Q105.rat (-3)*(x.b*x.b))⁻¹
  ⟨x.a*c,-x.b*c⟩⟩

end GExact
end YoungRuns1a
