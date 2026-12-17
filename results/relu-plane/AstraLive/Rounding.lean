import AstraLive.Costs

/-! A low cost gives a Boolean satisfying assignment and a nearby exact code. -/
noncomputable section
namespace Plane
open Finset
variable {m k c : ℕ} {e : ℝ}

lemma cap_small {v : ℝ} (h : cap v < e) (he : e ≤ 1) : |v| < e :=
  (min_lt_iff.mp h).resolve_left (not_lt.mpr he)

lemma box_small {l u x : ℝ} (h : box l u x < e) (he : e ≤ 1) :
    l-x < e ∧ x-u < e :=
  max_lt_iff.mp (max_lt_iff.mp ((min_lt_iff.mp h).resolve_left (not_lt.mpr he))).2

lemma clip_close {x : ℝ} (h : box 0 1 x < e) (he : e ≤ 1) :
    |x - ramp x| < e := by
  have hh := box_small h he
  have hp := lt_of_le_of_lt (box_nn _ _ _) h
  rcases le_total x 0 with a|a
  · rw [ramp_zero a, abs_lt]; constructor <;> linarith
  rcases le_total 1 x with b|b
  · rw [ramp_one b, abs_lt]; constructor <;> linarith
  rw [ramp, max_eq_right a, min_eq_right b, sub_self, abs_zero]; exact hp

lemma near_bits {x : Vars m k → ℝ}
    (h : ∀ i, bitCost (x i) < e) (he : e ≤ 1) :
    ∃ b : Vars m k → Bool, ∀ i, |x i - digit (b i)| < e := by
  have hb (i) : ∃ a : Bool, |x i - digit a| < e := by
    rcases min_lt_iff.mp ((min_lt_iff.mp (h i)).resolve_left (not_lt.mpr he)) with a|a
    · exact ⟨false, by simpa [digit] using a⟩
    · exact ⟨true, by simpa [digit] using a⟩
  exact ⟨fun i => (hb i).choose, fun i => (hb i).choose_spec⟩

lemma clause_round {x : Vars m k → ℝ} {b : Vars m k → Bool}
    (hx : ∀ i, |x i - digit (b i)| < e) (he : e ≤ 1/8) (l : Clause m k)
    (h : box 1 3 (score x l) < e) : 1 ≤ score (digit ∘ b) l := by
  have ha (a : Lit m k) : literal x a < literal (digit ∘ b) a + e := by
    have hh := abs_lt.mp (hx a.1)
    unfold literal
    simp only [Function.comp_apply]
    split <;> linarith
  have hs := (box_small h (by linarith)).1
  have hpos : 0 < score (digit ∘ b) l := by
    unfold score at *
    linarith [ha l.1,ha l.2.1,ha l.2.2]
  unfold score at *
  rcases boolean_lit b l.1 with a|a <;> rcases boolean_lit b l.2.1 with d|d <;>
    rcases boolean_lit b l.2.2 with j|j <;> linarith

lemma round_cost {f : CNF m k c} {x : Vars m k → ℝ} {y : Fin (m+1) → ℝ}
    (h : cost f x y < e) (he : e ≤ 1/8) :
    ∃ b : Vars m k → Bool, (∀ j, 1 ≤ score (digit ∘ b) (f j)) ∧
      |y 0 - pack m (fun i => b (.inl i)) (ramp (y (Fin.last m)))| < 2*e := by
  have hp := lt_of_le_of_lt (cost_bounds f x y).1 h
  have he1 : e ≤ 1 := by linarith
  let a := fun i => bitCost (x i)
  let d := fun j => box 1 3 (score x (f j))
  let v := box 0 1 (y (Fin.last m))
  let w := fun i : Fin m => cap (2*y i.castSucc-y i.succ-x (.inl i))
  change (∑ i, a i) + (∑ j, d j) + v + (∑ i, w i) < e at h
  have ha (i) (_ : i ∈ univ) : 0 ≤ a i := bit_nn _
  have hd (j) (_ : j ∈ univ) : 0 ≤ d j := box_nn _ _ _
  have hw (i) (_ : i ∈ univ) : 0 ≤ w i := cap_nn _
  have h1 := sum_nonneg ha
  have h2 := sum_nonneg hd
  have h3 := sum_nonneg hw
  have h4 : 0 ≤ v := box_nn _ _ _
  have hx (i) : a i < e := by linarith [single_le_sum ha (mem_univ i)]
  obtain ⟨b,hb⟩ := near_bits hx he1
  refine ⟨b,fun j => clause_round hb he (f j) ?_,?_⟩
  · change d j < e
    linarith [single_le_sum hd (mem_univ j)]
  · apply decode _ _ hp (clip_close (show v < e by linarith) he1)
    intro i
    have h5 : w i < e := by linarith [single_le_sum hw (mem_univ i)]
    have h6 := abs_lt.mp (cap_small h5 he1)
    have h7 := abs_lt.mp (hb (.inl i))
    rw [abs_lt]
    constructor <;> linarith only [h6,h7]

end Plane
