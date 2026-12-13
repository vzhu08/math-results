module

public import Pierce.Transition
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- An explicit norm bound for every relation supported on four of the sites.
   The input moment inequalities are separate hypotheses, as in §2. -/
@[expose] public section
namespace Pierce
open Finset

noncomputable section

abbrev Nodes := Fin 6 → ℝ

def moment (u : Nodes) (v : Row) (n : ℕ) : ℝ :=
  ∑ i, (v i : ℝ) * u i ^ n

def Close (u : Nodes) (v : Row) (η : ℝ) : Prop :=
  ∃ i, v i ≠ 0 ∧ ∀ j, j ≤ 3 → |moment u v j| ≤ η * |(v i : ℝ)|

theorem four (i p q : Fin 6) (hip : i ≠ p) (hiq : i ≠ q) (hpq : p ≠ q) :
    ∃ a b c : Fin 6, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧
      ∀ j : Fin 6, j ≠ i → j = p ∨ j = q ∨ j = a ∨ j = b ∨ j = c := by
  let t := ((univ.erase i).erase p).erase q
  have hc : t.card = 3 := by
    unfold t
    rw [card_erase_of_mem (by simp [Ne.symm hpq, Ne.symm hiq]),
        card_erase_of_mem (by simp [Ne.symm hip]),
        card_erase_of_mem (mem_univ i)]
    decide
  obtain ⟨a, b, c, _, _, _, habc⟩ := Finset.card_eq_three.mp hc
  have key (j : Fin 6) : (j = a ∨ j = b ∨ j = c) ↔ j ≠ q ∧ j ≠ p ∧ j ≠ i := by
    have h : j ∈ t ↔ j ∈ ({a,b,c} : Finset (Fin 6)) := by rw [habc]
    simpa [t] using h.symm
  have hi := key i
  simp only [ne_eq, not_true_eq_false, and_false, iff_false, not_or] at hi
  refine ⟨a,b,c,hi.1,hi.2.1,hi.2.2,?_⟩
  intro j hj
  by_cases h : j = p
  · exact .inl h
  by_cases h' : j = q
  · exact .inr (.inl h')
  exact .inr (.inr ((key j).mpr ⟨h', h, hj⟩))

private theorem interpolation (u : Nodes) (v : Row) (a b c : ℝ) :
    (∑ i, (v i : ℝ) * ((u i - a) * (u i - b) * (u i - c))) =
      moment u v 3 - (a+b+c) * moment u v 2 +
        (a*b+a*c+b*c) * moment u v 1 - a*b*c * moment u v 0 := by
  unfold moment
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

private theorem subbound (x y l m : ℝ) (hx : |x| ≤ l) (hy : |y| ≤ m) :
    |x-y| ≤ l+m := (abs_sub x y).trans (add_le_add hx hy)

private theorem addbound (x y l m : ℝ) (hx : |x| ≤ l) (hy : |y| ≤ m) :
    |x+y| ≤ l+m := (abs_add_le x y).trans (add_le_add hx hy)

private theorem mulbound (x y l m : ℝ) (hx : |x| ≤ l) (hy : |y| ≤ m) :
    |x*y| ≤ l*m := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem interp_bound {u : Nodes} {v : Row} {a b c M : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (h : ∀ j, j ≤ 3 → |moment u v j| ≤ M) :
    |∑ i, (v i : ℝ) * ((u i - a) * (u i - b) * (u i - c))| ≤ 8*M := by
  rw [interpolation]
  have t := addbound _ _ _ _ (addbound _ _ _ _ ha hb) hc
  have r := addbound _ _ _ _
    (addbound _ _ _ _ (mulbound _ _ _ _ ha hb) (mulbound _ _ _ _ ha hc))
    (mulbound _ _ _ _ hb hc)
  have s := mulbound _ _ _ _ (mulbound _ _ _ _ ha hb) hc
  refine (subbound _ _ _ _ (addbound _ _ _ _
    (subbound _ _ _ _ (h 3 (by decide)) (mulbound _ _ _ _ t (h 2 (by decide))))
    (mulbound _ _ _ _ r (h 1 (by decide)))) (mulbound _ _ _ _ s (h 0 (by decide)))).trans ?_
  exact le_of_eq (by ring)

theorem no_two_zeros {u : Nodes} {v : Row} {δ η : ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hδ : 0 < δ)
    (hg : ∀ i j, i ≠ j → δ ≤ |u i - u j|) (hsmall : 8*η < δ^3)
    (hv : Close u v η) (p q : Fin 6) (hpq : p ≠ q)
    (hp : v p = 0) (hq : v q = 0) : False := by
  obtain ⟨i, hi, hm⟩ := hv
  have hip : i ≠ p := fun h => hi (h.symm ▸ hp)
  have hiq : i ≠ q := fun h => hi (h.symm ▸ hq)
  obtain ⟨a,b,c,hia,hib,hic,ht⟩ := four i p q hip hiq hpq
  have upper := interp_bound (hu a) (hu b) (hu c) hm
  rw [sum_eq_single_of_mem i (mem_univ i)] at upper
  · simp only [abs_mul] at upper
    have hvi : 0 < |(v i : ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
    have hpair := mul_le_mul (hg i a hia) (hg i b hib) hδ.le (abs_nonneg _)
    have hprod := mul_le_mul hpair (hg i c hic) hδ.le (by positivity)
    have htot := mul_le_mul_of_nonneg_left hprod hvi.le
    have hlt := mul_lt_mul_of_pos_right hsmall hvi
    linarith only [htot, upper, hlt]
  · intro j _ hj
    rcases ht j hj with h | h | h | h | h <;> subst j <;> simp [hp,hq]

/-- From the quantitative analytic hypotheses, deduce the exact rank
condition used by the five-start theorem. -/
theorem separated_of_moments {u : Nodes} {x y : Row} {δ η : ℝ}
    (hu : ∀ i, |u i| ≤ 1) (hδ : 0 < δ)
    (hg : ∀ i j, i ≠ j → δ ≤ |u i - u j|) (hsmall : 8*η < δ^3)
    (hm : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → Close u (fun i => a*x i + b*y i) η) :
    Separated x y := by
  intro p q hpq he
  by_cases h : x p = 0 ∧ y p = 0
  · by_cases hx : x q = 0
    · apply no_two_zeros hu hδ hg hsmall (hm 1 0 (by decide)) p q hpq <;> simp [h.1, hx]
    · apply no_two_zeros hu hδ hg hsmall (hm (y q) (-x q) (.inr (neg_ne_zero.mpr hx))) p q hpq
      · simp [h.1,h.2]
      · ring
  · have hn : y p ≠ 0 ∨ -x p ≠ 0 := by omega
    apply no_two_zeros hu hδ hg hsmall (hm (y p) (-x p) hn) p q hpq
    · ring
    · linarith

end
end Pierce
