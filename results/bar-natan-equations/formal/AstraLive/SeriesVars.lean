import AstraLive.SeriesBase

namespace BarNatan
noncomputable section
open MvPowerSeries

def x : R := X false
def y : R := X true
def half : R := C (1/2 : ℚ)
def s := x + y
def t := (x - y) * half
def flip (b : Bool) : R := X (!b)
theorem flip_ok : HasSubst flip :=
  hasSubst_of_constantCoeff_zero (by simp [flip])
def swap : R →ₐ[ℚ] R := substAlgHom flip_ok
def u (p : R × R) := x * p.1 + y * p.2
def r4 (p : R × R) := (1 - y * (p.2 - p.1) * E (-u p)) * E s = E x
def solves (p : R × R) := r4 p ∧
  y * (1 + x * (p.2 - p.1) * E (-u p)) + x * e (s * half - u p) =
    e x * s * (1 - x * E (-swap (u p)) * swap p.2)
def represents (K : R) (p : R × R) := e (s * K - u p) = E t
def twist (p : R × R) :=
  let w := swap (u p)
  swap p.2 + half = 1 + p.1 ∧ swap p.1 + half = p.2 ∧
  e (-w - s * half) = e (-x - u p) ∧
  swap p.2 * E (-w) + e (-w) * E (-s * half) * half =
    E (-x) + e (-x) * p.1 * E (-u p)

@[simp] theorem cx : cc x = 0 := constantCoeff_X _
@[simp] theorem cy : cc y = 0 := constantCoeff_X _
@[simp] theorem cs : cc s = 0 := by simp [s]
@[simp] theorem ct : cc t = 0 := by simp [t]
@[simp] theorem cu (p : R × R) : cc (u p) = 0 := by simp [u]
@[simp] theorem sx : swap x = y := substAlgHom_X flip_ok false
@[simp] theorem sy : swap y = x := substAlgHom_X flip_ok true
@[simp] theorem shalf : swap half = half := by
  simp only [swap, half, substAlgHom_apply, subst_C]
@[simp] theorem ss : swap s = s := by simp [s, add_comm]
@[simp] theorem st : swap t = -t := by simp [t, ← neg_mul, neg_sub]
theorem half_add : half + half = 1 := by
  rw [half, ← map_add, show (1/2:ℚ)+1/2=1 by norm_num, map_one]

@[simp] theorem swap_swap (a : R) : swap (swap a) = a := by
  simp only [swap, substAlgHom_apply, subst_comp_subst_apply flip_ok flip_ok]
  have h : (fun i => subst flip (flip i)) = (X : Bool → R) := by
    funext i
    rw [show flip i = X (!i) from rfl, subst_X flip_ok]
    simp [flip]
  rw [h, ← map_algebraMap_eq_subst_X, Algebra.algebraMap_self, map_id]
  rfl

theorem swap_E {a : R} (ha : cc a = 0) : swap (E a) = E (swap a) := by
  simp only [swap, substAlgHom_apply, E, PowerSeries.subst_def]
  rw [subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ha).const flip_ok]
theorem swap_e {a : R} (ha : cc a = 0) : swap (e a) = e (swap a) := by
  simp only [e, map_add, map_one, map_mul, swap_E ha]

theorem swap_cc {a : R} (ha : cc a = 0) : cc (swap a) = 0 := by
  rw [swap, substAlgHom_apply]
  exact constantCoeff_subst_eq_zero flip_ok (by simp [flip]) ha

end
end BarNatan
