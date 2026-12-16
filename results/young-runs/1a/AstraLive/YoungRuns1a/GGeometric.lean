import AstraLive.YoungRuns1a.GAdjustment

noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open scoped Classical

structure LiftQ (d : ℂ) (u : Lattice) (f : FieldQ) : Prop where
  outside : ∀ x, ¬Quadrant x → u.val x = 0
  inside : ∀ i j : ℕ, u.val (i,j) = d^(i+j) * f i j

theorem LiftQ.unique {d : ℂ} {u v : Lattice} {f : FieldQ}
    (h : LiftQ d u f) (k : LiftQ d v f) : u = v := by
  apply lp.ext
  funext x
  by_cases hx : Quadrant x
  · rw [← lift_lower hx]
    exact (h.inside _ _).trans (k.inside _ _).symm
  · rw [h.outside _ hx,k.outside _ hx]

theorem LiftQ.add {d : ℂ} {u v : Lattice} {f g : FieldQ}
    (h : LiftQ d u f) (k : LiftQ d v g) : LiftQ d (u+v) (f+g) := by
  constructor
  · intro x hx
    rw [lp.coeFn_add,Pi.add_apply,h.outside _ hx,k.outside _ hx,zero_add]
  · intro i j
    simp only [lp.coeFn_add,Pi.add_apply,h.inside,k.inside,mul_add]

variable {x y : ℂ}

theorem geo_sq (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (fun p : Cell => ‖x^p.1 * y^p.2‖^2) := by
  have hs {z : ℂ} (hz : ‖z‖ < 1) : Summable (fun i : ℕ => (‖z‖^2)^i) :=
    summable_geometric_of_lt_one (sq_nonneg _) (pow_lt_one₀ (norm_nonneg _) hz (by decide))
  refine ((hs hx).mul_of_nonneg (hs hy) (fun _ => by positivity)
    (fun _ => by positivity)).congr ?_
  intro p
  rw [norm_mul,norm_pow,norm_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm 2 _,Nat.mul_comm 2 _]

def geometricQ (x y : ℂ) : Lattice :=
  if h : ‖x‖ < 1 ∧ ‖y‖ < 1 then
    filled (g := fun p => x^p.1*y^p.2) (geo_sq h.1 h.2) else 0

theorem geometricQ_entry (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (i j : ℕ) :
    (geometricQ x y).val (i,j) = x^i*y^j := by
  rw [geometricQ,dite_eq_left (And.intro hx hy)]
  exact filled_lift _ (i,j)

theorem geometricQ_outside (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) {p : Point} (hp : ¬ Quadrant p) :
    (geometricQ x y).val p = 0 := by
  rw [geometricQ,dite_eq_left (And.intro hx hy)]
  simp [filled,fill,hp]

end YoungRuns1a.GJet
