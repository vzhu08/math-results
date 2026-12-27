import AstraLive.Parametric
import AstraLive.BranchParity

-- Use the scalar normed space instance of the original analytic statement.
attribute [local instance 2000] NormedField.toNormedSpace

theorem BarNatan.classification :
    let E := fun z : ℝ => if z = 0 then (1 : ℝ) else (Real.exp z - 1) / z
    let A := fun g : ℝ × ℝ → ℝ => ∀ p, AnalyticAt ℝ g p
    let admissible := fun K : ℝ × ℝ → ℝ => A K ∧ ∀ x y, K (x,y) = K (y,x)
    let u := fun p : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) => fun x y : ℝ =>
      x * p.1 (x,y) + y * p.2 (x,y)
    let solves := fun p : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) =>
      A p.1 ∧ A p.2 ∧ ∀ x y : ℝ,
        let q := p.2 (x,y) - p.1 (x,y)
        let s := x + y
        1 - y * E (-u p x y) * q = E x / E s ∧
        y * (1 + x * E (-u p x y) * q) + x * Real.exp (s / 2 - u p x y) =
          Real.exp x * s * (1 - x * E (-u p y x) * p.2 (y,x))
    let represents := fun (K : ℝ × ℝ → ℝ) (p : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) =>
      ∀ x y, u p x y = -Real.log (E ((x - y) / 2)) + (x + y) * K (x,y)
    let balanced := fun p : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) =>
      ∀ x y, p.2 (x,y) = p.1 (y,x) + 1 / 2
    let parity := fun g : ℝ × ℝ → ℝ =>
      ∀ x y, g (x,y) + g (-x,-y) = 2 * g (0,0)
    (∀ K, admissible K → ∃! p, solves p ∧ represents K p) ∧
    (∀ p, solves p → ∃! K, admissible K ∧ represents K p) ∧
    (∀ p, solves p → (balanced p ↔ parity p.1 ∧ parity p.2)) ∧
    (∃! p, solves p ∧ balanced p) := by
  obtain ⟨F,h⟩ := BarNatan.AnalyticPair.profile_exists
  exact ⟨BarNatan.AnalyticPair.pair_for h,BarNatan.AnalyticPair.parameter_for h,
    fun _ hp => ⟨BarNatan.AnalyticPair.balanced_parity h hp,
      fun hr => BarNatan.AnalyticPair.parity_balanced h hp hr.1 hr.2⟩,
    BarNatan.AnalyticPair.unique_balanced h⟩
