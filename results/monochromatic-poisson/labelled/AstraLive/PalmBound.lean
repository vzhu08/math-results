import AstraLive.Replace

open Finset Real
namespace Colour
variable {I Ω : Type} [DecidableEq I] [Fintype Ω] [Nonempty Ω]

private theorem poi_step (S : Finset I) (i : I) (hi : i ∉ S) (q : I → ℝ) (F : Finset I → ℝ) :
    pois (insert i S) q F =
      exp (-q i) * (pois S q F + q i * pois S q (fun T => F (insert i T))) := by
  have h (T) (hT : T ∈ S.powerset) : i ∉ T := fun h => hi (mem_powerset.mp hT h)
  have dis : Disjoint S.powerset (S.powerset.image (insert i)) := by
    rw [disjoint_left]
    intro T ht hu
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    exact h _ ht (mem_insert_self _ _)
  have inj : Set.InjOn (insert i) (S.powerset : Set (Finset I)) := by
    intro x hx y hy he
    simpa only [erase_insert (h x hx), erase_insert (h y hy)] using
      congrArg (fun t : Finset I => t.erase i) he
  have eq :
      (∑ T ∈ S.powerset, (∏ j ∈ insert i T, q j) * F (insert i T)) =
        q i * ∑ T ∈ S.powerset, (∏ j ∈ T, q j) * F (insert i T) := by
    rw [mul_sum]
    exact sum_congr rfl fun T hT => by rw [prod_insert (h T hT), mul_assoc]
  unfold pois
  rw [sum_insert hi,neg_add,exp_add,powerset_insert,sum_union dis,sum_image inj,eq]
  ring

omit [DecidableEq I] in
/-- Remove a label whose outgoing charge is no greater than its incoming charge. -/
private theorem choose_row (S : Finset I) (h : S.Nonempty) (d : I → I → ℝ) :
    ∃ i ∈ S, (∑ j ∈ S, d i j) ≤ ∑ j ∈ S, d j i := by
  by_contra! no
  have r := sum_lt_sum_of_nonempty h no
  rw [sum_comm] at r
  exact lt_irrefl _ r

private theorem budget (m a b A B : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (h : b-A ≤ m) (h' : B ≤ m) :
    exp (-a) * (b - A + a * B) ≤ m := by
  have he : exp (-a) * (1+a) ≤ 1 := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one,add_comm]
    exact add_one_le_exp _
  calc
    _ ≤ exp (-a) * ((1+a)*m) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith [mul_le_mul_of_nonneg_left h' ha]
    _ ≤ m := by rw [← mul_assoc]; exact mul_le_of_le_one_left hm he

theorem palm_bound (X : Ω → Finset I) (force : I → Ω → Ω) (q : I → ℝ)
    (hp : Palm X force q) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (S : Finset I) (F : Finset I → ℝ) (hf : ∀ T, 0 ≤ F T ∧ F T ≤ 1) :
    avg (fun x => F (X x ∩ S)) - pois S q F ≤
      (∑ i ∈ S, (q i)^2) + ∑ i ∈ S, ∑ j ∈ S, discrepancy X force q i j := by
  let d := discrepancy X force q
  have nn (i j : I) : 0 ≤ d i j := by
    unfold d discrepancy
    split
    · exact le_rfl
    exact mul_nonneg (hq i).1 (div_nonneg
      (sum_nonneg fun x _ => by split <;> simp) (Nat.cast_nonneg _))
  change _ ≤ _ + ∑ i ∈ S, ∑ j ∈ S, d i j
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with hS | hS
    · subst S
      have pos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [avg,pois, nsmul_eq_mul, mul_div_cancel_left₀ _ pos]
    obtain ⟨i,hi,hcost⟩ := choose_row S hS d
    let T := S.erase i
    have hn : i ∉ T := notMem_erase _ _
    have e : insert i T = S := insert_erase hi
    have hd : d i i = 0 := by simp [d,discrepancy]
    have hcost' : (∑ j ∈ T, d i j) ≤ ∑ j ∈ T, d j i := by
      rw [← e,sum_insert hn,sum_insert hn,hd] at hcost
      simpa only [zero_add] using hcost
    have htot : (∑ l ∈ S, ∑ j ∈ S, d l j) =
        (∑ j ∈ T, d i j) + (∑ j ∈ T, d j i) + ∑ l ∈ T, ∑ j ∈ T, d l j := by
      rw [← e]
      simp only [sum_insert hn, hd, zero_add, sum_add_distrib, add_assoc]
    let M := (∑ j ∈ T, (q j)^2) + ∑ l ∈ T, ∑ j ∈ T, d l j
    have hm : 0 ≤ M := add_nonneg (sum_nonneg fun j _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn _ _)
    have a := ih T (erase_ssubset hi) F hf
    have b := ih T (erase_ssubset hi) (fun t => F (insert i t)) (fun _ => hf _)
    have bd := budget _ _ _ _ _ hm (hq i).1 a b
    have one := replace_one X force q hp hq T i hn F hf
    rw [htot, ← e, poi_step _ _ hn, sum_insert hn]
    unfold M at bd
    unfold d at *
    linarith only [bd,one,hcost']

end Colour
