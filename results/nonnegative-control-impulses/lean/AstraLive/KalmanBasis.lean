import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace NonnegativeControl.Kalman
open scoped ComplexConjugate

variable {ι : Type}

abbrev State (ι : Type) := ℝ × (ι → ℂ)

def moment (e : ι → ℂ) (n : ℕ) : State ι := ((-1)^n, fun j => e j ^ n)

lemma iterate (e : ι → ℂ) (n : ℕ) :
    (fun v : State ι => (-v.1, fun j => e j * v.2 j))^[n] (1, fun _ => 1) =
      moment e n := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [moment, pow_succ']

def node (e : ι → ℂ) : Option (ι ⊕ ι) → ℂ
  | none => -1
  | some (.inl j) => e j
  | some (.inr j) => conj (e j)

lemma node_inj {e : ι → ℂ} (hi : Function.Injective (fun j => (e j).im))
    (hp : ∀ j, 0 < (e j).im) : Function.Injective (node e) := by
  have neg (i : ι) : (e i).im ≠ 0 := (hp i).ne'
  have cross (i j : ι) : (e i).im ≠ -(e j).im := ne_of_gt (lt_trans (neg_neg_of_pos (hp j)) (hp i))
  rintro (_|i|i) (_|j|j) h
  all_goals
    have v := congrArg Complex.im h
    simp only [node, Complex.neg_im, Complex.one_im, neg_zero, Complex.conj_im] at v
  · rfl
  · exact (neg _ v.symm).elim
  · exact (neg _ (neg_eq_zero.mp v.symm)).elim
  · exact (neg _ v).elim
  · exact congrArg (fun i => some (Sum.inl i)) (hi v)
  · exact (cross _ _ v).elim
  · exact (neg _ (neg_eq_zero.mp v)).elim
  · exact (cross _ _ v.symm).elim
  · exact congrArg (fun i => some (Sum.inr i)) (hi (neg_inj.mp v))

lemma independent [Fintype ι] {e : ι → ℂ} (hi : Function.Injective (fun j => (e j).im))
    (hp : ∀ j, 0 < (e j).im) {N : ℕ} (hc : 1 + 2 * Fintype.card ι = N) :
    LinearIndependent ℝ (fun i : Fin N => moment e i.val) := by
  have hcard : Fintype.card (Option (ι ⊕ ι)) = N := by
    rw [Fintype.card_option, Fintype.card_sum]
    omega
  let u := (Fintype.equivFinOfCardEq hcard).symm
  have hu := (node_inj hi hp).comp u.injective
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have row (j : ι) : ∑ l : Fin N, (g l : ℂ) * (e j)^l.val = 0 := by
    have h := congrFun (congrArg Prod.snd hg) j
    simpa [moment, Prod.snd_sum, Finset.sum_apply, Complex.real_smul] using h
  have rows (x : Option (ι ⊕ ι)) : ∑ l : Fin N, (g l : ℂ) * (node e x)^l.val = 0 := by
    rcases x with _|j|j
    · have h := congrArg Prod.fst hg
      have h' := congrArg Complex.ofReal h
      simpa [node, moment, Prod.fst_sum, Complex.ofReal_sum] using h'
    · exact row j
    · simpa [node, map_sum] using congrArg (conj : ℂ → ℂ) (row j)
  have hz : (fun l => (g l : ℂ)) = 0 :=
    Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hu (fun j => rows (u j))
  simpa using congrFun hz i

lemma separates [Fintype ι] {e : ι → ℂ} {N : ℕ} (hc : 1 + 2 * Fintype.card ι = N)
    (hi : LinearIndependent ℝ (fun i : Fin N => moment e i.val))
    (p : State ι →L[ℝ] ℝ) (hp : ∀ n, p (moment e n) = 0) : p = 0 := by
  have hd : Fintype.card (Fin N) = Module.finrank ℝ (State ι) := by
    rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, hc, mul_comm (Fintype.card ι)]
  have top := hi.span_eq_top_of_card_eq_finrank' hd
  have sub : Submodule.span ℝ (Set.range (fun i : Fin N => moment e i.val)) ≤
      LinearMap.ker p.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hp i.val
  rw [top] at sub
  apply ContinuousLinearMap.ext
  intro x
  exact sub (Submodule.mem_top)

end NonnegativeControl.Kalman
