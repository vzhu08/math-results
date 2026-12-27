import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace BarNatan

open Real

private noncomputable def base (z : ℝ) :=
  if z = 0 then (1 : ℝ) else (exp z - 1) / z

private lemma exp_pair (z : ℝ) : exp (-z) * exp z = 1 := by
  rw [← exp_add, neg_add_cancel, exp_zero]

private lemma base_pos (z : ℝ) : 0 < base z := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [base, ite_eq_right h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h
  · simp [base, h]
  · rw [base, ite_eq_right h.ne']
    exact div_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h

private lemma mul_base (z : ℝ) : z * base z = exp z - 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [base, ite_eq_right hz, mul_div_cancel₀ _ hz]

private lemma mul_base_neg (z : ℝ) : z * base (-z) = 1 - exp (-z) := by
  linarith only [mul_base (-z)]

private lemma log_base_neg (z : ℝ) : log (base (-z)) = -z + log (base z) := by
  have h : base (-z) = exp (-z) * base z := by
    by_cases hz : z = 0
    · simp [hz]
    apply mul_left_cancel₀ hz
    rw [mul_base_neg, mul_left_comm, mul_base, mul_sub, exp_pair, mul_one]
  rw [h, log_mul (exp_pos _).ne' (base_pos _).ne', log_exp]

private lemma log_base_ne {z : ℝ} (hz : z ≠ 0) : log (base z) ≠ 0 := by
  intro h
  have he := exp_log (base_pos z)
  rw [h, exp_zero] at he
  have hm := mul_base z
  rw [← he, mul_one] at hm
  linarith only [hm, add_one_lt_exp hz]

private lemma add_base (x y : ℝ) :
    x * base x + y * (exp x * base y) = (x+y) * base (x+y) := by
  rw [mul_left_comm y, mul_base, mul_base, mul_base, exp_add]
  ring

/-- Recover the prescribed exponent even when that exponent vanishes. -/
private lemma recover (x y v : ℝ) (hs : x+y ≠ 0) :
    x * ((base x / base (x+y) - exp (-v)) / ((x+y)*base (-v))) +
      y * ((exp x * base y / base (x+y) - exp (-v)) / ((x+y)*base (-v))) = v := by
  have h : x * (base x / base (x+y)) + y * (exp x * base y / base (x+y)) = x+y := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, add_base,
      mul_div_cancel_right₀ _ (base_pos _).ne']
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (mul_ne_zero hs (base_pos _).ne')]
  calc
    _ = (x * (base x / base (x+y)) + y * (exp x * base y / base (x+y))) -
        (x+y)*exp (-v) := by ring
    _ = (x+y) * (1 - exp (-v)) := by rw [h]; ring
    _ = _ := by rw [← mul_base_neg]; ring

private lemma rescale (s u r : ℝ) (hs : s ≠ 0) :
    exp (-u) + s * base (-u) * ((r - exp (-u)) / (s * base (-u))) = r := by
  rw [mul_div_cancel₀ _ (mul_ne_zero hs (base_pos _).ne')]
  ring

private lemma weighted (s u a r : ℝ) (ha : exp (-u) + s * base (-u) * a = r) :
    exp (-u) * (u + (exp u - 1)*s*a) = u*r := by
  calc
    _ = exp (-u)*u + (exp (-u)*exp u - exp (-u))*s*a := by ring
    _ = u * (exp (-u) + s * base (-u) * a) := by rw [exp_pair, ← mul_base_neg]; ring
    _ = _ := by rw [ha]

private lemma first_rule (x y u f h : ℝ) (hs : x+y ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0)
    (hdef : u = x*f + y*h)
    (hf : exp (-u) + (x+y)*base (-u)*f = base x / base (x+y)) :
    exp (-x-y-u) * ((-y + exp u * (x+y)) * f + y*h) / ((x+y)*u) =
    exp (-x-y) * (exp x - 1) / ((exp (x+y) - 1) * x) := by
  have hn : (-y + exp u * (x+y)) * f + y*h = u + (exp u - 1)*(x+y)*f := by
    linarith only [hdef]
  rw [hn, sub_eq_add_neg (-x-y) u, exp_add, mul_assoc, weighted _ _ _ _ hf,
    ← mul_base x, ← mul_base (x+y)]
  have he := (base_pos (x+y)).ne'
  field_simp

/-- Both sides share the same expression after clearing their denominators.
No division by y occurs in the argument. -/
private lemma second_rule (x y u w f h g k : ℝ) (hs : x+y ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (hdef : u = x*f + y*h) (hwdef : w = x*g + y*k) (hwrel : w = u + (x-y)/2)
    (hh : exp (-u) + (x+y)*base (-u)*h = exp x * base y / base (x+y))
    (hk : exp (-w) + (x+y)*base (-w)*k = base y / base (x+y)) :
    exp (-x-u) * (x*y*(f-h) + exp u * y * (x+y) * h + exp ((x+y)/2) * x * u) /
      ((x+y)*u) = (exp (-w)*x*g + y*k)/w := by
  let common := x * exp (-w) + y * (base y / base (x+y))
  have he : exp (-x) * exp (-u) * exp ((x+y)/2) = exp (-w) := by
    rw [← exp_add, ← exp_add, hwrel]
    congr 1
    ring
  have hn : x*y*(f-h) + exp u * y * (x+y) * h =
      y * (u + (exp u - 1)*(x+y)*h) := by
    rw [hdef]
    ring
  have hleft : exp (-x-u) * (x*y*(f-h) + exp u * y * (x+y) * h + exp ((x+y)/2) * x * u)
      = u * common := by
    calc
      _ = exp (-x) * y * (exp (-u) * (u + (exp u - 1)*(x+y)*h)) +
          exp (-x) * exp (-u) * exp ((x+y)/2) * x * u := by
        rw [hn, sub_eq_add_neg (-x) u, exp_add]
        ring
      _ = u * (x * exp (-w) + y * (exp (-x) * exp x) * (base y / base (x+y))) := by
        rw [weighted _ _ _ _ hh, he]
        ring
      _ = _ := by rw [exp_pair, mul_one]
  have hright : (x+y) * (exp (-w)*x*g + y*k) = w * common := by
    calc
      _ = (x+y) * (exp (-w)*w + (1 - exp (-w))*y*k) := by rw [hwdef]; ring
      _ = w * (x*exp (-w) + y*(exp (-w) + (x+y)*base (-w)*k)) := by
        rw [← mul_base_neg]
        ring
      _ = _ := by rw [hk]
  rw [hleft, div_eq_div_iff (mul_ne_zero hs hu) hw]
  calc
    _ = u * (w * common) := by ring
    _ = _ := by rw [← hright]; ring

end BarNatan

theorem BarNatan.formula (K : ℝ → ℝ → ℝ) (hsym : ∀ a b, K a b = K b a)
    (x y : ℝ) (hs : x + y ≠ 0) :
    let E := fun z : ℝ => if z = 0 then (1 : ℝ) else (Real.exp z - 1) / z
    let U := fun a b : ℝ => -Real.log (E ((a - b) / 2)) + (a + b) * K a b
    let f := fun a b : ℝ => (E a / E (a + b) - Real.exp (-U a b)) /
      ((a + b) * E (-U a b))
    let h := fun a b : ℝ => (Real.exp a * E b / E (a + b) - Real.exp (-U a b)) /
      ((a + b) * E (-U a b))
    let u := x * f x y + y * h x y
    let g₁₂ := h y x
    let g₂₁ := f y x
    let w := x * g₁₂ + y * g₂₁
    u = U x y ∧ w = u + (x - y) / 2 ∧
    (K x y = 0 → x ≠ y → u ≠ 0 ∧ w ≠ 0) ∧
    (x ≠ 0 → u ≠ 0 → w ≠ 0 →
      Real.exp (-x - y - u) * ((-y + Real.exp u * (x + y)) * f x y + y * h x y) /
        ((x + y) * u) =
        Real.exp (-x - y) * (Real.exp x - 1) / ((Real.exp (x + y) - 1) * x) ∧
      Real.exp (-x - u) * (x * y * (f x y - h x y) + Real.exp u * y * (x + y) * h x y +
        Real.exp ((x + y) / 2) * x * u) / ((x + y) * u) =
        (Real.exp (-w) * x * g₁₂ + y * g₂₁) / w) := by
  intro E U f h u g₁₂ g₂₁ w
  have hs' : y + x ≠ 0 := by rwa [add_comm]
  have hu : u = U x y := BarNatan.recover x y (U x y) hs
  have hw : w = U y x := by
    calc
      w = y * f y x + x * h y x := add_comm _ _
      _ = _ := BarNatan.recover y x (U y x) hs'
  have hwrel : w = u + (x-y)/2 := by
    rw [hw, hu]
    change -Real.log (BarNatan.base ((y-x)/2)) + (y+x)*K y x =
      -Real.log (BarNatan.base ((x-y)/2)) + (x+y)*K x y + (x-y)/2
    rw [show (y-x)/2 = -((x-y)/2) by ring, BarNatan.log_base_neg, hsym y x]
    ring
  refine ⟨hu, hwrel, ?_, ?_⟩
  · intro hk hxy
    rw [hu, hw]
    dsimp only [U]
    rw [hsym y x, hk, mul_zero, mul_zero, add_zero, add_zero]
    exact ⟨neg_ne_zero.mpr (BarNatan.log_base_ne
      (div_ne_zero (sub_ne_zero.mpr hxy) two_ne_zero)),
      neg_ne_zero.mpr (BarNatan.log_base_ne
      (div_ne_zero (sub_ne_zero.mpr hxy.symm) two_ne_zero))⟩
  · intro hx hu0 hw0
    constructor
    · refine BarNatan.first_rule x y u (f x y) (h x y) hs hx hu0 rfl ?_
      rw [hu]
      exact BarNatan.rescale _ _ _ hs
    · refine BarNatan.second_rule x y u w (f x y) (h x y) g₁₂ g₂₁ hs hu0 hw0 rfl rfl hwrel ?_ ?_
      · rw [hu]
        exact BarNatan.rescale _ _ _ hs
      · rw [hw, add_comm x y]
        exact BarNatan.rescale _ _ _ hs'
