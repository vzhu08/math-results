import AstraLive.HitModel
import AstraLive.Weights

noncomputable section
open Finset RangeTest
namespace SparseHits

private theorem one_factor (q δ : ℝ) (hq : 0 ≤ q) (h : q ≤ δ) (hd : δ < 1) :
    Real.exp (-q / (1-δ)) ≤ 1-q := by
  have hδ : 0 < 1-δ := sub_pos.mpr hd
  have ha : q ≤ q/(1-δ) * (1-q) :=
    calc
      q = q/(1-δ) * (1-δ) := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ q/(1-δ) * (1-q) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (div_nonneg hq hδ.le)
  rw [neg_div,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  linarith only [ha,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (q/(1-δ)))
    (sub_nonneg.mpr (h.trans hd.le))]

variable (g : Gates)

private theorem no_hits (s : Finset ℕ) :
    g.mass s 0 = avg g.U g.p (avoid 1 g.B s) := by
  unfold Gates.mass
  congr 1
  funext x
  induction s using Finset.induction_on with
  | empty => simp [Gates.count,avoid]
  | @insert i s hi ih =>
    unfold Gates.count avoid at *
    rw [sum_insert hi,prod_insert hi]
    by_cases h : g.B i ⊆ x
    · simp [hit,h]
    · simpa [hit,h] using ih

private theorem avoid_exp (s : Finset ℕ) (hs : s ⊆ g.I)
    (δ : ℝ) (hd : δ < 1) (hq : ∀ i ∈ s, g.q i ≤ δ) :
    Real.exp (-(g.mean s)/(1-δ)) ≤ avg g.U g.p (avoid 1 g.B s) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : avoid 1 g.B ∅ = fun _ => 1 := by funext x; simp [avoid]
    simp [Gates.mean,h,avg_one]
  | @insert i s hi ih =>
    have his := mem_insert_self i s
    have ih' := ih (Subset.trans (subset_insert _ _) hs)
      (fun j hj => hq j (mem_insert_of_mem hj))
    have hq' := hq i his
    have hmean : g.mean (insert i s) = g.q i + g.mean s := sum_insert hi
    rw [hmean,neg_add,add_div,Real.exp_add]
    refine le_trans (mul_le_mul (one_factor _ _ (prob_nn g.lo _) hq' hd) ih'
      (Real.exp_pos _).le (sub_nonneg.mpr (hq'.trans hd.le))) ?_
    have hprod : avoid 1 g.B (insert i s) =
        fun x => avoid 1 g.B s x - hit (g.B i) x * avoid 1 g.B s x := by
      funext x
      simp only [avoid,prod_insert hi,sub_mul,one_mul]
    rw [hprod,avg_sub,sub_mul,one_mul]
    exact sub_le_sub_left (avg_hit_le g.lo g.hi (g.sub i (hs his))
      (avoid_anti g.B zero_le_one le_rfl s)) _

/-- Weight the experiment forcing the support of entry i by its hit probability. -/
private def pair (s : Finset ℕ) (f : ℕ → Finset ℕ → ℝ) :=
  ∑ i ∈ s, g.q i * avg g.U g.p (f i)

variable (s : Finset ℕ)

private theorem pair_add (f h : ℕ → Finset ℕ → ℝ) :
    pair g s (f + h) = pair g s f + pair g s h := by
  simp only [pair,Pi.add_apply,avg,mul_add,sum_add_distrib]

private theorem pair_sub (f h : ℕ → Finset ℕ → ℝ) :
    pair g s (f - h) = pair g s f - pair g s h := by
  simp only [pair,Pi.sub_apply,avg,mul_sub,sum_sub_distrib]

private theorem pair_mono {f h : ℕ → Finset ℕ → ℝ}
    (le : ∀ i ∈ s, ∀ x, f i x ≤ h i x) : pair g s f ≤ pair g s h :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (avg_mono g.lo g.hi (le i hi)) (prob_nn g.lo _)

private theorem pair_same (f : Finset ℕ → ℝ) :
    pair g s (fun _ => f) = g.mean s * avg g.U g.p f := by
  rw [Gates.mean,sum_mul]
  rfl

private theorem count_sum (x : Finset ℕ) :
    (g.count s x : ℝ) = ∑ i ∈ s, hit (g.B i) x := by
  simp [Gates.count,hit]

private theorem first_moment (hs : s ⊆ g.I) :
    avg g.U g.p (fun x => (g.count s x : ℝ)) = g.mean s := by
  simp only [count_sum]
  rw [avg_sum _ _ _ (fun i => hit (g.B i))]
  exact sum_congr rfl fun i hi => avg_hit (g.sub i (hs hi)) _

private theorem pair_forced (hs : s ⊆ g.I) (f : ℕ → ℝ) :
    pair g s (fun i x => f (g.count s (x ∪ g.B i))) =
      avg g.U g.p (fun x => (g.count s x : ℝ) * f (g.count s x)) := by
  let h := fun i x => hit (g.B i) x * f (g.count s x)
  calc
    _ = ∑ i ∈ s, avg g.U g.p (h i) :=
      sum_congr rfl fun i hi =>
        (avg_hit_mul (g.sub i (hs hi)) g.p (fun x => f (g.count s x))).symm
    _ = _ := by
      rw [← avg_sum]
      simp only [h,← sum_mul,count_sum]

private def old (i : ℕ) (x : Finset ℕ) : ℕ := if g.B i ⊆ x then 1 else 0

private theorem old_bound (hs : s ⊆ g.I) (δ : ℝ) (hq : ∀ i ∈ s, g.q i ≤ δ) :
    pair g s (fun i x => (old g i x : ℝ)) ≤ δ * g.mean s := by
  rw [Gates.mean,mul_sum]
  apply sum_le_sum
  intro i hi
  have he : (fun x => (old g i x : ℝ)) = hit (g.B i) := by
    funext x
    simp [old,hit]
  dsimp only
  rw [he,avg_hit (g.sub i (hs hi))]
  exact mul_le_mul_of_nonneg_right (hq i hi) (prob_nn g.lo _)

private theorem gain (i : ℕ) (hi : i ∈ s) (x : Finset ℕ) :
    g.count s x + 1 ≤ g.count s (x ∪ g.B i) + old g i x := by
  have hm : g.count (s.erase i) x ≤ g.count (s.erase i) (x ∪ g.B i) := by
    apply sum_le_sum
    intro j _
    by_cases hj : g.B j ⊆ x
    · simp [hj,Subset.trans hj (subset_union_left (s₂ := g.B i))]
    · simp [hj]
  have ins (y : Finset ℕ) :
      g.count s y = old g i y + g.count (s.erase i) y :=
    (add_sum_erase s (fun j => old g j y) hi).symm
  have hu : old g i (x ∪ g.B i) = 1 := ite_eq_left subset_union_right
  rw [ins x,ins (x ∪ g.B i),hu]
  omega

private theorem indicator_error (a b h k : ℕ) (hg : a + 1 ≤ b + h) :
    |(if b = k+1 then (1:ℝ) else 0) - (if a = k then 1 else 0)| ≤
      (b:ℝ) - a - 1 + h + h := by
  by_cases hb : b = a + 1
  · simp [hb]
  have he : (a:ℝ) + 1 + 1 ≤ b + (h:ℝ) + h := by
    exact_mod_cast (show a + 1 + 1 ≤ b + h + h by omega)
  refine le_trans ?_ (show (1:ℝ) ≤ _ by linarith only [he])
  split_ifs <;> norm_num

theorem balance (g : Gates) (s : Finset ℕ) (hs : s ⊆ g.I)
    (δ : ℝ) (hd : δ < 1) (hq : ∀ i ∈ s, g.q i ≤ δ) :
    Real.exp (-(g.mean s)/(1-δ)) ≤ g.mass s 0 ∧
    g.mean s - δ * g.mean s ≤ g.var s ∧
    ∀ k : ℕ, |((k:ℝ)+1) * g.mass s (k+1) - g.mean s * g.mass s k| ≤
      g.var s - g.mean s + 2 * δ * g.mean s := by
  refine ⟨by rw [no_hits]; exact avoid_exp g s hs δ hd hq, ?_⟩
  let F := fun i x => (g.count s (x ∪ g.B i) : ℝ)
  let H := fun _ : ℕ => fun x => (g.count s x : ℝ)
  let J := fun i x => (old g i x : ℝ)
  have hf : pair g s F = g.moment s 2 := by
    simpa only [Gates.moment,sq] using pair_forced g s hs (fun n => (n:ℝ))
  have hh : pair g s H = (g.mean s)^2 := by
    unfold H
    rw [pair_same,first_moment g s hs,sq]
  have ho : pair g s 1 = g.mean s := by
    change pair g s (fun _ _ => 1) = _
    rw [pair_same,avg_one,mul_one]
  have hj : pair g s J ≤ δ * g.mean s := old_bound g s hs δ hq
  constructor
  · have h : pair g s (H + 1) ≤ pair g s (F + J) := by
      apply pair_mono
      intro i hi x
      simp only [H,F,J,Pi.add_apply,Pi.one_apply]
      exact_mod_cast gain g s i hi x
    rw [pair_add,pair_add,hh,ho,hf] at h
    unfold Gates.var
    linarith only [h,hj]
  intro k
  let X := fun i x => if g.count s (x ∪ g.B i) = k+1 then (1:ℝ) else 0
  let Y := fun _ : ℕ => fun x => if g.count s x = k then (1:ℝ) else 0
  have hx : pair g s X = ((k:ℝ)+1) * g.mass s (k+1) := by
    refine (pair_forced g s hs (fun n => if n = k+1 then 1 else 0)).trans ?_
    rw [Gates.mass,← avg_mul]
    congr 1
    funext x
    by_cases h : g.count s x = k+1 <;> simp [h]
  have hy : pair g s Y = g.mean s * g.mass s k := pair_same g s _
  let D := F - H - 1 + J + J
  have hu : pair g s D ≤ g.var s - g.mean s + 2 * δ * g.mean s := by
    unfold D Gates.var
    rw [pair_add,pair_add,pair_sub,pair_sub,hf,hh,ho]
    linarith only [hj]
  have he (i : ℕ) (hi : i ∈ s) (x : Finset ℕ) :
      |X i x - Y i x| ≤ D i x := indicator_error _ _ _ k (gain g s i hi x)
  rw [← hx,← hy]
  refine le_trans (abs_le.mpr ⟨?_,?_⟩) hu
  · rw [neg_le,neg_sub,← pair_sub]
    exact pair_mono g s fun i hi x =>
      (le_abs_self (Y i x - X i x)).trans ((abs_sub_comm _ _).le.trans (he i hi x))
  · rw [← pair_sub]
    exact pair_mono g s fun i hi x => (le_abs_self _).trans (he i hi x)

end SparseHits
end
