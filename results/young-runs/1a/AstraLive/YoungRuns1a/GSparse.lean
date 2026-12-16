import AstraLive.YoungRuns1a.GBulkTransport

/-! Most mixed coefficients are zero. Skip products forced to vanish
by a zero input or by the shape of the two independent variables. -/
namespace YoungRuns1a

inductive Sparse
  | zero
  | nz (num : Bulk)

namespace Sparse

def encode (x : GExact) := if x = 0 then zero else nz (Bulk.encode x)
def decode : Sparse → GExact
  | zero => 0
  | nz x => x.decode

instance : Zero Sparse := ⟨zero⟩
instance : One Sparse := ⟨nz 1⟩
instance : Neg Sparse := ⟨fun
  | zero => zero
  | nz x => nz (-x)⟩
instance : Add Sparse := ⟨fun
  | zero, y => y
  | x, zero => x
  | nz x, nz y => nz (x+y)⟩
instance : Sub Sparse := ⟨fun x y => x + -y⟩
instance : Mul Sparse := ⟨fun
  | zero, _ => zero
  | _, zero => zero
  | nz x, nz y => nz (x*y)⟩
instance : Inv Sparse := ⟨fun
  | zero => zero
  | nz x => nz x⁻¹⟩

theorem decode_encode (x : GExact) : (encode x).decode = x := by
  unfold encode
  split
  · subst x; rfl
  · exact Bulk.decode_encode x

theorem decode_zero : decode 0 = 0 := rfl

theorem decode_add (x y : Sparse) : decode (x+y) = decode x + decode y := by
  have l (u : GExact) : 0 + u = u := by
    apply Bulk.eq_ext <;> exact zero_add _
  have r (u : GExact) : u + 0 = u := by
    apply Bulk.eq_ext <;> exact add_zero _
  cases x with
  | zero => exact (l _).symm
  | nz x =>
    cases y with
    | zero => exact (r _).symm
    | nz y => exact Bulk.decode_add x y

theorem zero_prod (x : GExact) : 0 * x = 0 ∧ x * 0 = 0 := by
  have l (u : Q105) : 0 * u = 0 ∧ u * 0 = 0 := by
    change Q105.mk (0*u.a+105*0*u.b) (0*u.b+0*u.a) = 0 ∧
      Q105.mk (u.a*0+105*u.b*0) (u.a*0+u.b*0) = 0
    simp only [zero_mul,mul_zero,add_zero]
    exact ⟨rfl,rfl⟩
  change GExact.mk (0*x.a+Q105.rat (-3)*(0*x.b)) (0*x.b+0*x.a) = 0 ∧
    GExact.mk (x.a*0+Q105.rat (-3)*(x.b*0)) (x.a*0+x.b*0) = 0
  rw [(l x.a).1,(l x.b).1,(l x.a).2,(l x.b).2,(l _).2]
  decide +kernel

theorem decodes : Bulk.Preserves decode := by
  have hn (x : Sparse) : decode (-x) = -decode x := by
    cases x with
    | zero => decide +kernel
    | nz x => exact Bulk.decode_neg x
  refine ⟨rfl,Bulk.decode_one,decode_add,fun x y => ?_,hn,fun x y => ?_,fun x => ?_⟩
  · change decode (x + -y) = _
    rw [decode_add,hn]
    apply Bulk.eq_ext <;> exact (sub_eq_add_neg _ _).symm
  · cases x with
    | zero => exact (zero_prod (decode y)).1.symm
    | nz x =>
      cases y with
      | zero => exact (zero_prod (decode (.nz x))).2.symm
      | nz y => exact Bulk.decode_mul x y
  · cases x with
    | zero => decide +kernel
    | nz x => exact Bulk.decode_inv x

end Sparse
end YoungRuns1a
