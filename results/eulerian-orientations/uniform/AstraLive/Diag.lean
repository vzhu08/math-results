import AstraLive.Stationary
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Classical
open Finset Real Polynomial
namespace PortField

variable {S V E : Type} [Fintype S] [Fintype V] [Fintype E]

private theorem orbit (x y : S → Bool)
    (h : (univ.filter (fun i => x i = true)).card =
      (univ.filter (fun i => y i = true)).card) :
    ∃ σ : Equiv.Perm S, y = x ∘ σ := by
  have ht : Fintype.card {i // y i = true} =
      Fintype.card {i // x i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h.symm
  have hf : Fintype.card {i // ¬ y i = true} =
      Fintype.card {i // ¬ x i = true} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, ht]
  let et := Fintype.equivOfCardEq ht
  let ef := Fintype.equivOfCardEq hf
  let ey := Equiv.sumCompl (fun i => y i = true)
  let ex := Equiv.sumCompl (fun i => x i = true)
  refine ⟨ey.symm.trans ((Equiv.sumCongr et ef).trans ex), ?_⟩
  funext i
  obtain ⟨a, rfl⟩ := ey.surjective i
  change y (ey a) = x (ex (Equiv.sumCongr et ef (ey.symm (ey a))))
  rw [ey.symm_apply_apply]
  cases a with
  | inl j =>
    change y j.val = x (et j).val
    exact Eq.trans j.property (Eq.symm (et j).property)
  | inr j =>
    change y j.val = x (ef j).val
    have hfalse : ∀ b : Bool, b ≠ true → b = false := by
      intro b hb
      cases b
      · rfl
      · exact (hb rfl).elim
    exact (hfalse _ j.property).trans (hfalse _ (ef j).property).symm

private def red (u : S → Bool) := (univ.filter fun i => u i = true).card

private def polynomial (F : (S → Bool) → ℝ) := ∑ c, C (F c) * X^(red c)

private theorem coeff (F : (S → Bool) → ℝ) (hf : ∀ (σ : Equiv.Perm S) c, F (c ∘ σ) = F c)
    (c : S → Bool) :
    (polynomial F).coeff (red c) =
      ((univ.filter fun u : S → Bool => red c = red u).card : ℝ) * F c := by
  rw [polynomial,finsetSum_coeff,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro u _
  rw [coeff_C_mul_X_pow]
  split
  next h =>
    obtain ⟨σ,rfl⟩ := orbit c u h
    exact hf σ c
  next => rfl

private theorem eval_real (F : (S → Bool) → ℝ) (t : ℝ) :
    (polynomial F).eval t = site F (fun _ => weight t) := by
  simp [polynomial,red,site,weight,eval_finsetSum,← prod_filter]

theorem separate (F G : (S → Bool) → ℝ)
    (hf : ∀ (σ : Equiv.Perm S) c, F (c ∘ σ) = F c)
    (hg : ∀ (σ : Equiv.Perm S) c, G (c ∘ σ) = G c)
    (h : ∀ t : ℝ, site F (fun _ => weight t) = site G (fun _ => weight t)) :
    F = G := by
  have e : polynomial F = polynomial G := Polynomial.funext (fun t => by
    rw [eval_real,eval_real,h])
  funext c
  have eq := congrArg (fun p : ℝ[X] => p.coeff (red c)) e
  rw [coeff F hf,coeff G hg] at eq
  have pos : 0 < (univ.filter fun u : S → Bool => red c = red u).card :=
    card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr pos.ne')
  exact eq

theorem extend (F : (S → Bool) → ℝ) (p : ℝ[X])
    (h : ∀ t : ℝ, site F (fun _ => weight t) = p.eval t) (z : ℂ) :
    (∑ c, (F c:ℂ) * ∏ i, if c i then z else 1) = (p.map Complex.ofRealHom).eval z := by
  have he : polynomial F = p := Polynomial.funext (fun t => by rw [eval_real,h])
  rw [← he]
  simp [polynomial,red,Polynomial.map_sum,eval_finsetSum,← prod_filter]

end PortField
end
