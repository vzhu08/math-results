import AstraLive.YoungRuns1a.GBulk
import Mathlib.Tactic.FieldSimp

namespace YoungRuns1a.Bulk
open YoungRuns

@[simp] theorem decode_encode (p : GExact) : (encode p).decode = p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  have ha := a.den_pos
  have hb := b.den_pos
  have hc := c.den_pos
  have hd := d.den_pos
  simp only [decode, encode]
  push_cast
  congr 2
  all_goals
    refine Eq.trans ?_ (Rat.num_div_den _)
    field_simp

@[simp] theorem decode_zero : decode 0 = 0 := by decide +kernel
@[simp] theorem decode_one : decode 1 = 1 := by decide +kernel
@[simp] theorem decode_inv (p : Bulk) : decode p⁻¹ = (decode p)⁻¹ :=
  decode_encode _

@[simp] theorem decode_neg (p : Bulk) : decode (-p) = -decode p := by
  change GExact.mk ⟨((-p.a:ℤ):ℚ)/p.e,((-p.b:ℤ):ℚ)/p.e⟩
    ⟨((-p.c:ℤ):ℚ)/p.e,((-p.d:ℤ):ℚ)/p.e⟩ = _
  simp only [Int.cast_neg,neg_div]
  rfl

theorem eq_ext {p q : GExact} (a : p.a.a = q.a.a) (b : p.a.b = q.a.b)
    (c : p.b.a = q.b.a) (d : p.b.b = q.b.b) : p = q := by
  rcases p with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rcases q with ⟨⟨_,_⟩,⟨_,_⟩⟩
  congr 2

@[simp] theorem decode_add (p q : Bulk) : decode (p+q) = decode p + decode q := by
  have hp := p.pos
  have hq := q.pos
  apply eq_ext
  all_goals
    simp only [decode, show p+q = Bulk.mk (p.a*q.e+q.a*p.e) (p.b*q.e+q.b*p.e)
        (p.c*q.e+q.c*p.e) (p.d*q.e+q.d*p.e) (p.e*q.e) (Nat.mul_pos p.pos q.pos) from rfl,
      show ∀ x y : GExact, x+y = ⟨x.a+y.a,x.b+y.b⟩ from fun _ _ => rfl,
      show ∀ x y : Q105, x+y = ⟨x.a+y.a,x.b+y.b⟩ from fun _ _ => rfl]
    push_cast
    field_simp

@[simp] theorem decode_sub (p q : Bulk) : decode (p-q) = decode p - decode q := by
  change decode (p + -q) = _
  rw [decode_add, decode_neg]
  apply eq_ext <;> exact (sub_eq_add_neg _ _).symm

@[simp] theorem decode_mul (p q : Bulk) : decode (p*q) = decode p * decode q := by
  have hp := p.pos
  have hq := q.pos
  apply eq_ext
  all_goals
    simp only [decode, show p*q = Bulk.mk (p.a*q.a+105*p.b*q.b+(-3)*(p.c*q.c+105*p.d*q.d))
        (p.a*q.b+p.b*q.a+(-3)*(p.c*q.d+p.d*q.c))
        (p.a*q.c+p.c*q.a+105*(p.b*q.d+p.d*q.b))
        (p.a*q.d+p.d*q.a+p.b*q.c+p.c*q.b) (p.e*q.e) (Nat.mul_pos p.pos q.pos) from rfl,
      show ∀ x y : GExact, x*y = ⟨x.a*y.a+Q105.rat (-3)*(x.b*y.b),x.a*y.b+x.b*y.a⟩ from
        fun _ _ => rfl,
      show ∀ x y : Q105, x*y = ⟨x.a*y.a+105*x.b*y.b,x.a*y.b+x.b*y.a⟩ from fun _ _ => rfl,
      show ∀ x y : Q105, x+y = ⟨x.a+y.a,x.b+y.b⟩ from fun _ _ => rfl, Q105.rat]
    push_cast
    field_simp
    ring

end YoungRuns1a.Bulk
