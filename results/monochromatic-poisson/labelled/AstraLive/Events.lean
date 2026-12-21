import AstraLive.TVModel
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Real Filter Topology
namespace Colour
variable {I Ω : Type} [DecidableEq I] [Fintype Ω] [Nonempty Ω]

omit [DecidableEq I] in
private theorem mass_nn [Fintype I] (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (n : I → ℕ) :
    0 ≤ pmass q n :=
  mul_nonneg (exp_pos _).le (prod_nonneg fun i _ =>
    div_nonneg (pow_nonneg (hq i) _) (Nat.cast_nonneg _))

private theorem exp_series (t : ℝ) :
    HasSum (fun n : ℕ => t^n / (n.factorial:ℝ)) (exp t) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable t).hasSum

/-- Box sums are products of partial exponential series. Every finite family
of configurations fits into all sufficiently large boxes. -/
private theorem normalize_mass [Fintype I] (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    HasSum (pmass q) 1 := by
  let box (N : ℕ) := Fintype.piFinset (fun _ : I => range N)
  let term (i : I) (n : ℕ) := q i ^ n / (n.factorial : ℝ)
  have hl : Tendsto (fun N => ∏ i, ∑ n ∈ range N, term i n)
      atTop (𝓝 (∏ i, exp (q i))) :=
    tendsto_finsetProd univ fun i _ => (exp_series (q i)).tendsto_sum_nat
  have hbox : Tendsto (fun N => ∑ m ∈ box N, pmass q m) atTop (𝓝 1) := by
    have h := hl.const_mul (exp (-(∑ i, q i)))
    rw [← exp_sum univ q, ← exp_add, neg_add_cancel, exp_zero] at h
    refine h.congr' (Eventually.of_forall fun N => ?_)
    dsimp only
    rw [prod_univ_sum (fun _ : I => range N) term,mul_sum]
    rfl
  refine hasSum_of_isLUB_of_nonneg 1 (mass_nn q hq) ⟨?_,?_⟩
  · rintro _ ⟨S,rfl⟩
    apply ge_of_tendsto hbox
    filter_upwards [eventually_gt_atTop (S.sup fun m => univ.sup m)] with N hN
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => mass_nn q hq m)
    intro m hm
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    exact lt_of_le_of_lt ((le_sup (f := m) (mem_univ i)).trans
      (le_sup (f := fun n => univ.sup n) hm)) hN
  · intro b hb
    apply le_of_tendsto hbox
    exact Eventually.of_forall fun N => hb ⟨box N,rfl⟩

private theorem binary_injective : Function.Injective (binary (I := I)) := by
  intro S T h
  ext i
  have hi := congrFun h i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
    simp [binary,hs,ht] at hi ⊢

private theorem binary_mass [Fintype I] (q : I → ℝ) (S : Finset I) :
    pmass q (binary S) = exp (-(∑ i, q i)) * ∏ i ∈ S, q i := by
  unfold pmass
  congr 1
  calc
    _ = ∏ i, if i ∈ S then q i else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [binary,hi]
    _ = _ := by rw [prod_ite_mem,univ_inter]

open scoped Classical in
omit [DecidableEq I] in
private theorem restricted [Fintype I] (q : I → ℝ) (hn : HasSum (pmass q) 1)
    (A : Set (I → ℕ)) :
    Summable (fun n => if n ∈ A then pmass q n else 0) := by
  have he : A.indicator (pmass q) = fun n => if n ∈ A then pmass q n else 0 := by
    funext n
    simp [Set.indicator]
  rw [← he]
  exact hn.summable.indicator A

omit [DecidableEq I] in
private theorem poisson_full [Fintype I] (q : I → ℝ) (hn : HasSum (pmass q) 1)
    (A : Set (I → ℕ)) : poisson q A + poisson q Aᶜ = 1 := by
  classical
  unfold poisson
  rw [← (restricted q hn A).tsum_add (restricted q hn Aᶜ)]
  refine Eq.trans (tsum_congr ?_) hn.tsum_eq
  intro n
  by_cases h : n ∈ A <;> simp [h]

private theorem event_full (X : Ω → Finset I) (A : Set (I → ℕ)) :
    event X A + event X Aᶜ = 1 := by
  classical
  unfold event avg
  rw [←add_div,←sum_add_distrib,div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [one_mul]
  calc
    _ = ∑ _ : Ω, (1 : ℝ) := by
      apply sum_congr rfl
      intro x _
      by_cases h : binary (X x) ∈ A <;> simp [h]
    _ = _ := by simp

open scoped Classical in
private theorem binary_le [Fintype I] (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hn : HasSum (pmass q) 1) (A : Set (I → ℕ)) :
    pois univ q (fun S => if binary S ∈ A then 1 else 0) ≤ poisson q A := by
  let D := (univ : Finset I).powerset.image binary
  have hpos (n : I → ℕ) (_ : n ∉ D) : 0 ≤ if n ∈ A then pmass q n else 0 := by
    split
    · exact mass_nn q hq n
    · exact le_rfl
  refine le_trans (le_of_eq ?_) ((restricted q hn A).sum_le_tsum D hpos)
  unfold D pois
  rw [sum_image binary_injective.injOn,mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases h : binary S ∈ A <;> simp [h,binary_mass]

theorem all_events [Fintype I] (X : Ω → Finset I) (q : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (C : ℝ)
    (h : ∀ F : Finset I → ℝ, (∀ T, 0 ≤ F T ∧ F T ≤ 1) →
      avg (fun x => F (X x)) - pois univ q F ≤ C) :
    (HasSum (pmass q) 1) ∧
    ∀ A : Set (I → ℕ), |event X A - poisson q A| ≤ C := by
  classical
  have hn := normalize_mass q hq
  refine ⟨hn,?_⟩
  have upper (A : Set (I → ℕ)) : event X A - poisson q A ≤ C := by
    refine le_trans (sub_le_sub_left (binary_le q hq hn A) _) (h _ ?_)
    intro S
    split <;> simp
  intro A
  refine abs_le.mpr ⟨?_,upper A⟩
  linarith only [upper Aᶜ,event_full X A,poisson_full q hn A]

end Colour