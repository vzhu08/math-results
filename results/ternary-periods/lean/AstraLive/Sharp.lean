import AstraLive.Statement
import AstraLive.Faces
import Mathlib.Data.Fintype.BigOperators

namespace Nussbaum

variable {n : ℕ}

def binary (v : Vertex n) : State n := fun i => if v i then 2 else 0

theorem binary_inj : Function.Injective (binary (n := n)) := by
  intro v w he
  funext i
  have e := congrFun he i
  cases hv : v i <;> cases hw : w i <;> simp_all [binary]

def literal (i : Fin n) (b : Bool) : Formula n :=
  if b then .var i else .neg (.var i)

theorem test_lit (i : Fin n) (b : Bool) (v : Vertex n) :
    (literal i b).eval (binary v) = if v i = b then 2 else 0 := by
  cases b <;> cases he : v i <;> simp [literal, Formula.eval, binary, he]

theorem value_and (P Q : Prop) [Decidable P] [Decidable Q] :
    min (if P then (2 : Fin 3) else 0) (if Q then 2 else 0) =
    if P ∧ Q then 2 else 0 := by
  by_cases h : P <;> by_cases k : Q <;> simp only [h, k, ite_true, ite_false,
    true_and, false_and] <;> rfl

theorem value_or (P Q : Prop) [Decidable P] [Decidable Q] :
    max (if P then (2 : Fin 3) else 0) (if Q then 2 else 0) =
    if P ∨ Q then 2 else 0 := by
  by_cases h : P <;> by_cases k : Q <;> simp only [h, k, ite_true, ite_false,
    true_or, false_or] <;> rfl

theorem pattern (a : Vertex n) (s : Finset (Fin n)) :
    ∃ f : Formula n, ∀ v : Vertex n,
      f.eval (binary v) = if ∀ i ∈ s, v i = a i then 2 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 2, by simp [Formula.eval]⟩
  | insert i s _ ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨.conj (literal i (a i)) f, ?_⟩
    intro v
    simp only [Formula.eval, test_lit, hf, Finset.forall_mem_insert]
    exact value_and _ _

theorem truth_table (s : Finset (Vertex n)) :
    ∃ f : Formula n, ∀ v : Vertex n,
      f.eval (binary v) = if v ∈ s then 2 else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0, by simp [Formula.eval]⟩
  | insert a s _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := pattern a Finset.univ
    refine ⟨.disj g f, ?_⟩
    intro v
    have e : (∀ i ∈ (Finset.univ : Finset (Fin n)), v i = a i) ↔ v = a := by
      simp [funext_iff]
    simp only [Formula.eval, hg, hf, e, Finset.mem_insert]
    exact value_or _ _

theorem realize (T : Vertex n → Vertex n) :
    ∃ f : Fin n → Formula n, ∀ v, transform f (binary v) = binary (T v) := by
  let s (i : Fin n) := Finset.univ.filter fun v => T v i = true
  refine ⟨fun i => (truth_table (s i)).choose, ?_⟩
  intro v
  funext i
  exact (truth_table (s i)).choose_spec v |>.trans (by simp [s, binary])

open Function

/-- The previously known sharpness example, via a full truth table. -/
theorem maximum_attained (n : ℕ) : ∃ (f : Fin n → Formula n) (x : State n),
    minimalPeriod (transform f) x = 2 ^ n := by
  let p := 2 ^ n
  have hpos : 0 < p := Nat.pow_pos (by decide)
  let : NeZero p := ⟨hpos.ne'⟩
  let e : ZMod p ≃ Vertex n := Fintype.equivOfCardEq (by
    simp [Vertex, ZMod.card, p])
  obtain ⟨f, hf⟩ := realize (fun v => e (e.symm v + 1))
  let x := binary (e 0)
  have iter (k : ℕ) : (transform f)^[k] x = binary (e k) := by
    induction k with
    | zero => simp [x]
    | succ k ih => rw [iterate_succ_apply', ih, hf]; simp
  have iff_period (k : ℕ) : IsPeriodicPt (transform f) k x ↔ p ∣ k := by
    change (transform f)^[k] x = binary (e 0) ↔ _
    rw [iter, binary_inj.eq_iff, e.injective.eq_iff, ZMod.natCast_eq_zero_iff]
  have hp := (iff_period p).mpr (dvd_refl p)
  refine ⟨f, x, le_antisymm (hp.minimalPeriod_le hpos) ?_⟩
  exact Nat.le_of_dvd (hp.minimalPeriod_pos hpos)
    ((iff_period _).mp (isPeriodicPt_minimalPeriod _ _))

end Nussbaum
