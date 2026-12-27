import AstraLive.Formula

open Real

theorem BarNatan.elementary (K : ℝ → ℝ → ℝ) (hsym : ∀ a b, K a b = K b a)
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
  exact BarNatan.formula K hsym x y hs
