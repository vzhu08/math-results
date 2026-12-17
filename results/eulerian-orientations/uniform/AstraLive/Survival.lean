import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sampling a fixed-size set of vertices without replacement. -/

open Finset Real
open scoped Classical
noncomputable section

namespace CircuitSample
variable {V : Type} [Fintype V]

private def sampleSum (x : V → ℝ) (s : Finset V) (j : ℕ) : ℝ :=
  ∑ T ∈ s.powersetCard j, ∏ i ∈ T, x i

omit [Fintype V] in
private theorem sampleSum_nonneg (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (s : Finset V) (j : ℕ) : 0 ≤ sampleSum x s j := by
  unfold sampleSum
  exact Finset.sum_nonneg fun T _ => Finset.prod_nonneg fun i _ => hx i

omit [Fintype V] in
private theorem miss_filter (s : Finset V) (i : V) (j : ℕ) :
    (s.erase i).powersetCard j = (s.powersetCard j).filter (fun T => i ∉ T) := by
  apply Finset.ext
  intro T
  rw [mem_powersetCard, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨⟨?_, hc⟩, ?_⟩
    · intro v hv
      exact (mem_erase.mp (h hv)).2
    · intro hi
      exact (mem_erase.mp (h hi)).1 rfl
  · rintro ⟨⟨h, hc⟩, hi⟩
    refine ⟨?_, hc⟩
    intro v hv
    refine mem_erase.mpr ⟨?_, h hv⟩
    intro he
    subst v
    exact hi hv

private theorem hit_sum (x : V → ℝ) (s : Finset V) (i : V) (hi : i ∈ s)
    (j : ℕ) :
    x i * sampleSum x (s.erase i) j =
      ∑ T ∈ (s.powersetCard (j + 1)).filter (fun T => i ∈ T), ∏ v ∈ T, x v := by
  have hmiss : ∀ T ∈ (s.erase i).powersetCard j, i ∉ T := by
    intro T hT
    rw [miss_filter] at hT
    exact (mem_filter.mp hT).2
  unfold sampleSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self _ _⟩
    · intro v hv
      rcases mem_insert.mp hv with he | hv'
      · subst v
        exact hi
      · exact (mem_erase.mp (hsub hv')).2
    · rw [Finset.card_insert_of_notMem (hmiss T hT), hc]
  · intro A hA B hB h
    have he : (insert i A : Finset V).erase i = (insert i B : Finset V).erase i :=
      congrArg (fun U : Finset V => U.erase i) h
    rw [Finset.erase_insert (hmiss A hA), Finset.erase_insert (hmiss B hB)] at he
    exact he
  · intro T hT
    obtain ⟨hT', hiT⟩ := mem_filter.mp hT
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT'
    refine ⟨T.erase i, mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hiT⟩
    · intro v hv
      obtain ⟨hne, hv'⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨hne, hsub hv'⟩
    · rw [Finset.card_erase_of_mem hiT, hc, Nat.add_sub_cancel]
  · intro T hT
    rw [Finset.prod_insert (hmiss T hT)]

private theorem sampleSum_succ (x : V → ℝ) (s : Finset V) (i : V)
    (hi : i ∈ s) (j : ℕ) :
    sampleSum x s (j + 1) =
      x i * sampleSum x (s.erase i) j + sampleSum x (s.erase i) (j + 1) := by
  rw [hit_sum x s i hi j]
  unfold sampleSum
  rw [miss_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro T _
  by_cases h : i ∈ T <;> simp [h]

private theorem erase_antitone (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (j : ℕ) (i l : V) (hil : x i ≤ x l) :
    sampleSum x (univ.erase l) j ≤ sampleSum x (univ.erase i) j := by
  by_cases h : i = l
  · subst l
    exact le_rfl
  cases j with
  | zero => simp [sampleSum, Finset.powersetCard_zero]
  | succ j =>
    have hi : i ∈ (univ : Finset V).erase l := mem_erase.mpr ⟨h, mem_univ _⟩
    have hl : l ∈ (univ : Finset V).erase i := mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩
    have he : ((univ : Finset V).erase l).erase i = ((univ : Finset V).erase i).erase l := by
      apply Finset.ext
      intro v
      simp [Finset.mem_erase, and_comm]
    rw [sampleSum_succ x _ i hi j, sampleSum_succ x _ l hl j, he]
    exact add_le_add (mul_le_mul_of_nonneg_right hil (sampleSum_nonneg x hx _ _)) le_rfl

private theorem sum_erasures (x : V → ℝ) (j : ℕ) :
    (∑ i : V, sampleSum x (univ.erase i) j) =
      ((Fintype.card V - j : ℕ) : ℝ) * sampleSum x univ j := by
  unfold sampleSum
  calc
    _ = ∑ i : V, ∑ T ∈ (univ : Finset V).powersetCard j,
          if i ∉ T then (∏ v ∈ T, x v) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [miss_filter, Finset.sum_filter]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro T hT
      have hf : (univ : Finset V).filter (fun i => i ∉ T) = univ \ T := by
        apply Finset.ext
        intro v
        simp
      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
        (mem_powersetCard.mp hT).2]

private theorem weighted_erasures (x : V → ℝ) (j : ℕ) :
    (∑ i : V, x i * sampleSum x (univ.erase i) j) =
      ((j + 1 : ℕ) : ℝ) * sampleSum x univ (j + 1) := by
  calc
    _ = ∑ i : V, ∑ T ∈ (univ : Finset V).powersetCard (j + 1),
          if i ∈ T then (∏ v ∈ T, x v) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [hit_sum x univ i (mem_univ i) j, Finset.sum_filter]
    _ = _ := by
      unfold sampleSum
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro T hT
      have hf : (univ : Finset V).filter (fun i => i ∈ T) = T := by
        apply Finset.ext
        intro v
        simp
      rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
        (mem_powersetCard.mp hT).2]

private theorem pair_bound (x g : V → ℝ)
    (hg : ∀ i l, x i ≤ x l → g l ≤ g i) :
    (Fintype.card V : ℝ) * (∑ i, x i * g i) ≤ (∑ i, x i) * (∑ i, g i) := by
  have hp : ∀ i l, x i * g i + x l * g l ≤ x i * g l + x l * g i := by
    intro i l
    rcases le_total (x i) (x l) with h | h
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg i l h))]
    · linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg l i h))]
  have hs : (∑ i, ∑ l, (x i * g i + x l * g l)) ≤
      ∑ i, ∑ l, (x i * g l + x l * g i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hp i l
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hs
  simp only [← Finset.mul_sum, ← Finset.sum_mul] at hs
  linarith only [hs]

private theorem sampleSum_bound (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (q : ℝ) (hq : 0 ≤ q) (hn : 0 < (Fintype.card V : ℝ))
    (hm : (∑ i, x i) ≤ (Fintype.card V : ℝ) * q) (j : ℕ) :
    sampleSum x univ j ≤ sampleSum (fun _ : V => q) univ j := by
  induction j with
  | zero => simp [sampleSum, Finset.powersetCard_zero]
  | succ j ih =>
    have he : (∑ i : V, sampleSum x (univ.erase i) j) ≤
        ∑ i : V, sampleSum (fun _ : V => q) (univ.erase i) j := by
      rw [sum_erasures x j, sum_erasures (fun _ : V => q) j]
      exact mul_le_mul_of_nonneg_left ih (by positivity)
    have hnonneg : 0 ≤ ∑ i : V, sampleSum x (univ.erase i) j :=
      Finset.sum_nonneg fun i _ => sampleSum_nonneg x hx _ _
    refine le_of_mul_le_mul_left ?_ (show 0 < ((j + 1 : ℕ) : ℝ) by positivity)
    rw [← weighted_erasures x j, ← weighted_erasures (fun _ : V => q) j]
    refine le_of_mul_le_mul_left ?_ hn
    calc
      _ ≤ (∑ i, x i) * (∑ i : V, sampleSum x (univ.erase i) j) :=
        pair_bound x (fun i => sampleSum x (univ.erase i) j) (erase_antitone x hx j)
      _ ≤ ((Fintype.card V : ℝ) * q) *
          (∑ i : V, sampleSum (fun _ : V => q) (univ.erase i) j) :=
        mul_le_mul hm he hnonneg (mul_nonneg hn.le hq)
      _ = _ := by rw [mul_assoc, Finset.mul_sum]

private theorem sampleSum_const (q : ℝ) (j : ℕ) :
    sampleSum (fun _ : V => q) univ j =
      (Nat.choose (Fintype.card V) j : ℝ) * q ^ j := by
  unfold sampleSum
  calc
    _ = ∑ _T ∈ (univ : Finset V).powersetCard j, q ^ j := by
      refine Finset.sum_congr rfl ?_
      intro T hT
      rw [Finset.prod_const, (mem_powersetCard.mp hT).2]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]

private theorem exp_neg_quadratic {u : ℝ} (hu : 0 ≤ u) :
    exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have he := Real.quadratic_le_exp_of_nonneg hu
  have hp : 0 ≤ 1 - u + u ^ 2 / 2 := by
    linarith only [sq_nonneg (u - 1)]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos u)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ ≤ (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2) := by
      linarith only [sq_nonneg (u ^ 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left he hp

theorem sample_penalty (k : V → ℝ) (r a b : ℝ) (t : ℕ)
    (ht : t ≤ Fintype.card V) (hk : ∀ i, 0 ≤ k i) (hr : ∀ i, k i ≤ r)
    (hb : 0 ≤ b) (hscale : Fintype.card V * a ≤ t * b * (1 - r * b / 2)) :
    (∑ T ∈ (univ : Finset V).powersetCard t, exp (-b * ∑ i ∈ T, k i)) ≤
      (Nat.choose (Fintype.card V) t : ℝ) * exp (-a * ∑ i, k i) := by
  by_cases hn : Fintype.card V = 0
  · have ht0 : t = 0 := le_antisymm (ht.trans (le_of_eq hn)) (Nat.zero_le t)
    have hV : (univ : Finset V) = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_univ, hn])
    subst t
    simp [hV, Finset.powersetCard_zero]
  have hn' : 0 < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let K := ∑ i, k i
  let c := b * (1 - r * b / 2)
  let z := -c * K / (Fintype.card V : ℝ)
  let x : V → ℝ := fun i => exp (-b * k i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hk i
  have hz : (Fintype.card V : ℝ) * z = -c * K := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn'.ne'
  have hx : ∀ i, 0 ≤ x i := fun i => (Real.exp_pos _).le
  have hpoint : ∀ i, x i ≤ 1 - c * k i := by
    intro i
    change exp (-b * k i) ≤ 1 - (b * (1 - r * b / 2)) * k i
    rw [neg_mul]
    refine (exp_neg_quadratic (mul_nonneg hb (hk i))).trans ?_
    have hp := mul_nonneg (sq_nonneg b) (mul_nonneg (hk i) (sub_nonneg.mpr (hr i)))
    linarith only [hp]
  have hm : (∑ i, x i) ≤ (Fintype.card V : ℝ) * exp z := by
    calc
      _ ≤ ∑ i, (1 - c * k i) := Finset.sum_le_sum fun i _ => hpoint i
      _ = (Fintype.card V : ℝ) * (z + 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ, ← Finset.mul_sum, mul_add, hz]
        dsimp [K]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hn'.le
  have hs : (t : ℝ) * z ≤ -a * K := by
    refine le_of_mul_le_mul_left ?_ hn'
    rw [mul_left_comm, hz]
    dsimp [c]
    linarith only [mul_le_mul_of_nonneg_right hscale hK]
  calc
    _ = sampleSum x univ t := by
      unfold sampleSum
      refine Finset.sum_congr rfl ?_
      intro T _
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ sampleSum (fun _ : V => exp z) univ t :=
      sampleSum_bound x hx (exp z) (Real.exp_pos z).le hn' hm t
    _ = (Nat.choose (Fintype.card V) t : ℝ) * exp ((t : ℝ) * z) := by
      rw [sampleSum_const, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)

end CircuitSample

/- Continuation of the original sampleSum proofs. -/

noncomputable section
open Finset Real
open scoped Classical
namespace CircuitSample

variable {V I : Type} [Fintype V]

def goodSample (T A : Finset V) (F : Finset I) (S : I → Finset V) (L : ℕ) : Prop :=
  Disjoint T A ∧ ∀ i ∈ F, (T ∩ S i).card ≤ L

theorem hit_mgf (t : ℕ) (hn : 0 < Fintype.card V) (S : Finset V)
    (z : ℝ) (hz : 0 ≤ z) :
    (∑ T ∈ (univ : Finset V).powersetCard t, exp (z * (T ∩ S).card)) ≤
      (Nat.choose (Fintype.card V) t : ℝ) *
        exp ((t * (S.card : ℝ) / Fintype.card V) * (exp z - 1)) := by
  let x : V → ℝ := fun i => if i ∈ S then exp z else 1
  let u : ℝ := (S.card : ℝ) / Fintype.card V * (exp z - 1)
  have hnR : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have hx (i : V) : 0 ≤ x i := by
    dsimp only [x]
    split
    · exact (add_nonneg hz zero_le_one).trans (Real.add_one_le_exp z)
    · exact zero_le_one
  have hfilter (T : Finset V) : T.filter (fun i => i ∈ S) = T ∩ S := by
    ext i
    simp
  have hprod (T : Finset V) :
      exp (z * (T ∩ S).card) = ∏ i ∈ T, x i := by
    dsimp only [x]
    rw [← Finset.prod_filter, hfilter, Finset.prod_const, mul_comm z,
      Real.exp_nat_mul]
  have hm : (∑ i, x i) ≤ (Fintype.card V : ℝ) * exp u := by
    have hx' (i : V) : x i = (if i ∈ S then exp z - 1 else 0) + 1 := by
      by_cases hi : i ∈ S <;> simp [x, hi]
    calc
      (∑ i, x i) = (S.card : ℝ) * (exp z - 1) + (Fintype.card V : ℝ) := by
        simp only [hx']
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter,
          Finset.univ_inter]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
      _ = (Fintype.card V : ℝ) * (u + 1) := by
        dsimp only [u]
        field_simp [hnR.ne']
      _ ≤ (Fintype.card V : ℝ) * exp u :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) hnR.le
  calc
    _ = sampleSum x univ t := by
      unfold sampleSum
      exact Finset.sum_congr rfl (fun T _ => hprod T)
    _ ≤ sampleSum (fun _ : V => exp u) univ t :=
      sampleSum_bound x hx (exp u) (Real.exp_pos u).le hnR hm t
    _ = (Nat.choose (Fintype.card V) t : ℝ) * (exp u) ^ t :=
      sampleSum_const (V := V) (exp u) t
    _ = _ := by
      rw [← Real.exp_nat_mul]
      dsimp only [u]
      rw [← mul_assoc, ← mul_div_assoc]

private theorem miss_cost (t : ℕ) (hn : 0 < Fintype.card V) (A : Finset V) :
    (∑ T ∈ (univ : Finset V).powersetCard t, if Disjoint T A then (0 : ℝ) else 1) ≤
      (Nat.choose (Fintype.card V) t : ℝ) * (2 * (t * (A.card : ℝ) / Fintype.card V)) := by
  let ρ := t * (A.card : ℝ) / Fintype.card V
  let N : ℝ := Nat.choose (Fintype.card V) t
  let U := (univ : Finset V).powersetCard t
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hu : (∑ _T ∈ U, (1 : ℝ)) = N := by simp [U,N]
  by_cases hρ : 1 ≤ 2 * ρ
  · refine le_trans (b := ∑ _T ∈ U, (1 : ℝ)) (sum_le_sum fun T _ => ?_) ?_
    · split <;> norm_num
    rw [hu]
    exact le_mul_of_one_le_right hN hρ
  let c := exp (1/2) - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hc' : c ≤ 1 := by
    have he := (le_abs_self _).trans (Real.abs_exp_sub_one_le
      (show |(1:ℝ)/2| ≤ 1 by norm_num))
    norm_num at he
    unfold c
    linarith
  have hr : 0 ≤ ρ := by unfold ρ; positivity
  have hx : exp (ρ * c) - 1 ≤ 2 * (ρ * c) := by
    have habs : |ρ * c| ≤ 1 := by rw [abs_of_nonneg (mul_nonneg hr hc.le)]; nlinarith
    simpa [abs_of_nonneg (mul_nonneg hr hc.le)] using
      (le_abs_self _).trans (Real.abs_exp_sub_one_le habs)
  apply le_of_mul_le_mul_left _ hc
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ T ∈ U, (exp (1/2 * (T ∩ A).card) - 1) := by
      refine sum_le_sum fun T _ => ?_
      split
      · rw [mul_zero]
        exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
      · next h =>
        rw [mul_one]
        have hcard : 1 ≤ ((T ∩ A).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h)
        exact sub_le_sub (Real.exp_le_exp.mpr (by linarith)) le_rfl
    _ ≤ N * exp (ρ*c) - N := by
      rw [sum_sub_distrib,hu]
      exact sub_le_sub (hit_mgf t hn A (1/2) (by norm_num)) le_rfl
    _ ≤ _ := by
      change _ ≤ c * (N * (2 * ρ))
      linarith only [mul_le_mul_of_nonneg_left hx hN]

private theorem long_cost (t L : ℕ) (hn : 0 < Fintype.card V) (A : Finset V)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : t * (A.card : ℝ) / Fintype.card V ≤ (1 - p) * L) :
    (∑ T ∈ (univ : Finset V).powersetCard t,
      if (T ∩ A).card ≤ L then (0 : ℝ) else 1) ≤
      (Nat.choose (Fintype.card V) t : ℝ) * exp (-(p ^ 2 * L / 4)) := by
  apply le_of_mul_le_mul_left _ (Real.exp_pos (p/2 * L))
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ T ∈ (univ : Finset V).powersetCard t,
    exp (p/2 * (T ∩ A).card)) (sum_le_sum fun T _ => ?_) ?_
  · split
    · rw [mul_zero]; exact (Real.exp_pos _).le
    · next hT =>
      rw [mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (le_of_not_ge hT)) (by positivity))
  refine (hit_mgf t hn A (p/2) (by positivity)).trans ?_
  rw [mul_left_comm (exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  have hz := Real.abs_exp_sub_one_sub_id_le (show |p/2| ≤ 1 by
    rw [abs_of_nonneg (by positivity)]; linarith)
  have he : exp (p/2) - 1 ≤ p/2 + (p/2)^2 := by linarith [le_abs_self (exp (p/2)-1-p/2)]
  refine (mul_le_mul h he (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    (mul_nonneg (by linarith) (Nat.cast_nonneg _))).trans ?_
  linarith only [show 0 ≤ p^3 * (L : ℝ) by positivity]

theorem survive (t L : ℕ) (hn : 0 < Fintype.card V) (A : Finset V)
    (F : Finset I) (S : I → Finset V) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : ∀ i ∈ F, t * ((S i).card : ℝ) / Fintype.card V ≤ (1 - p) * L) :
    (Nat.choose (Fintype.card V) t : ℝ) *
      (1 - 2 * (t * (A.card : ℝ) / Fintype.card V) -
        F.card * exp (-(p ^ 2 * L / 4))) ≤
    ∑ T ∈ (univ : Finset V).powersetCard t, if goodSample T A F S L then (1 : ℝ) else 0 := by
  let U := (univ : Finset V).powersetCard t
  let N : ℝ := Nat.choose (Fintype.card V) t
  let ρ := t * (A.card : ℝ) / Fintype.card V
  let E := exp (-(p ^ 2 * L / 4))
  let bad (T : Finset V) (i : I) : ℝ := if (T ∩ S i).card ≤ L then 0 else 1
  have u : (∑ _T ∈ U, (1 : ℝ)) = N := by simp [U,N]
  have hb : (∑ T ∈ U, ∑ i ∈ F, bad T i) ≤ F.card * (N * E) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => long_cost t L hn (S i) p hp hp' (h i hi)
  calc
    _ ≤ ∑ T ∈ U, (1 - (if Disjoint T A then (0 : ℝ) else 1) - ∑ i ∈ F, bad T i) := by
      rw [sum_sub_distrib, sum_sub_distrib, u]
      change N * (1 - 2 * ρ - F.card * E) ≤ _
      have hA : (∑ T ∈ U, if Disjoint T A then (0 : ℝ) else 1) ≤ N * (2 * ρ) :=
        miss_cost t hn A
      linarith only [hb,hA]
    _ ≤ _ := by
      refine sum_le_sum fun T _ => ?_
      have bn (i : I) (_ : i ∈ F) : 0 ≤ bad T i := by unfold bad; split <;> norm_num
      have bs := sum_nonneg bn
      by_cases hD : Disjoint T A
      · rw [ite_eq_left hD]
        split
        · linarith
        · next hg =>
          have hn' : ¬ ∀ i ∈ F, (T ∩ S i).card ≤ L := fun hh => hg ⟨hD,hh⟩
          push Not at hn'
          obtain ⟨i,hi,hl⟩ := hn'
          have he : bad T i = 1 := ite_eq_right (not_le.mpr hl)
          linarith [single_le_sum bn hi]
      · rw [ite_eq_right hD]
        split <;> linarith

end CircuitSample
