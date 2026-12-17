import AstraLive.Digits

noncomputable section
namespace Plane
open Finset
variable {m k c : ℕ}

lemma count_pos (m k c : ℕ) : 0 < count m k c := by unfold count; positivity
lemma bit_nn (x : ℝ) : 0 ≤ bitCost x :=
  le_min zero_le_one (le_min (abs_nonneg _) (abs_nonneg _))
lemma box_nn (l u x : ℝ) : 0 ≤ box l u x := le_min zero_le_one (le_max_left _ _)
lemma cap_nn (x : ℝ) : 0 ≤ cap x := le_min zero_le_one (abs_nonneg _)
lemma cap_le (x : ℝ) : cap x ≤ 1 := min_le_left _ _
lemma ramp_nn (x : ℝ) : 0 ≤ ramp x := le_min zero_le_one (le_max_left _ _)
lemma ramp_le (x : ℝ) : ramp x ≤ 1 := min_le_left _ _
lemma ramp_zero {x : ℝ} (h : x ≤ 0) : ramp x = 0 := by
  rw [ramp, max_eq_left h, min_eq_right zero_le_one]
lemma ramp_one {x : ℝ} (h : 1 ≤ x) : ramp x = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

lemma cost_bounds (f : CNF m k c) (x : Vars m k → ℝ) (y : Fin (m+1) → ℝ) :
    0 ≤ cost f x y ∧ cost f x y ≤ count m k c := by
  unfold cost
  constructor
  · exact add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun _ _ => bit_nn _)
      (sum_nonneg fun _ _ => box_nn _ _ _)) (box_nn _ _ _)) (sum_nonneg fun _ _ => cap_nn _)
  · have a := sum_le_sum (s := univ) (fun i (_ : i ∈ univ) =>
      show bitCost (x i) ≤ 1 from min_le_left _ _)
    have b := sum_le_sum (s := univ) (fun j (_ : j ∈ univ) =>
      show box 1 3 (score x (f j)) ≤ 1 from min_le_left _ _)
    have d := sum_le_sum (s := univ) (fun (i : Fin m) (_ : i ∈ univ) =>
      cap_le (2*y i.castSucc - y i.succ - x (.inl i)))
    simpa [Vars, count] using add_le_add (add_le_add (add_le_add a b)
      (show box 0 1 (y (Fin.last m)) ≤ 1 from min_le_left _ _)) d

lemma saturated (f : CNF m k c) :
    cost f (fun _ => 6) (fun _ => 3) = count m k c := by
  have h (l : Clause m k) : box 1 3 (score (fun _ => 6) l) = 1 := by
    unfold score literal
    cases l.1.2 <;> cases l.2.1.2 <;> cases l.2.2.2 <;> norm_num [box]
  simp only [cost, h]
  norm_num [bitCost, box, cap, count, Vars, abs_of_neg]

lemma box_zero {l u x : ℝ} (h : l ≤ x ∧ x ≤ u) : box l u x = 0 := by
  rw [box, max_eq_left (max_le (sub_nonpos.mpr h.1) (sub_nonpos.mpr h.2)),
    min_eq_right zero_le_one]

lemma boolean_lit (b : Vars m k → Bool) (l : Lit m k) :
    literal (digit ∘ b) l = 0 ∨ literal (digit ∘ b) l = 1 := by
  unfold literal
  cases l.2 <;> cases h : b l.1 <;> simp [h, digit]

lemma realize {f : CNF m k c} (hf : trueQ f) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) :
    ∃ x y, cost f x y = 0 ∧ y 0 = v := by
  obtain ⟨u,y,h0,h1,h2⟩ := encode m v hv
  obtain ⟨b,hb,hs⟩ := hf u
  refine ⟨digit ∘ b,y,?_,h0⟩
  have hz (i : Vars m k) : bitCost ((digit ∘ b) i) = 0 := by
    simp only [Function.comp_apply]
    cases b i <;> norm_num [digit, bitCost]
  have hc (j : Fin c) : box 1 3 (score (digit ∘ b) (f j)) = 0 := by
    refine box_zero ⟨hs j,?_⟩
    have h (l : Lit m k) : literal (digit ∘ b) l ≤ 1 := by
      rcases boolean_lit b l with a|a <;> linarith
    unfold score
    linarith [h (f j).1,h (f j).2.1,h (f j).2.2]
  have hr (i : Fin m) :
      cap (2*y i.castSucc - y i.succ - (digit ∘ b) (.inl i)) = 0 := by
    simp [cap, hb, h2]
  simp only [cost, hz, hc, hr, box_zero h1, sum_const_zero, add_zero]

end Plane
