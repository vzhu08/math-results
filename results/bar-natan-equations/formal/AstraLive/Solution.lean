import AstraLive.Balanced

theorem BarNatan.formal :
    let x : MvPowerSeries Bool ℚ := MvPowerSeries.X false
    let y : MvPowerSeries Bool ℚ := MvPowerSeries.X true
    let half : MvPowerSeries Bool ℚ := MvPowerSeries.C (1 / 2 : ℚ)
    let s := x + y
    let t := (x - y) * half
    let swap := fun z : MvPowerSeries Bool ℚ =>
      MvPowerSeries.subst (fun b : Bool => MvPowerSeries.X (Bool.not b)) z
    let E := fun z : MvPowerSeries Bool ℚ =>
      PowerSeries.subst z (PowerSeries.mk fun n => (Nat.factorial (n+1) : ℚ)⁻¹)
    let e := fun z : MvPowerSeries Bool ℚ => 1 + z * E z
    let u := fun p : MvPowerSeries Bool ℚ × MvPowerSeries Bool ℚ => x * p.1 + y * p.2
    let r4 := fun p : MvPowerSeries Bool ℚ × MvPowerSeries Bool ℚ =>
      (1 - y * (p.2 - p.1) * E (-u p)) * E s = E x
    let solves := fun p : MvPowerSeries Bool ℚ × MvPowerSeries Bool ℚ =>
      r4 p ∧ y * (1 + x * (p.2 - p.1) * E (-u p)) + x * e (s * half - u p) =
        e x * s * (1 - x * E (-swap (u p)) * swap p.2)
    let represents := fun (K : MvPowerSeries Bool ℚ)
        (p : MvPowerSeries Bool ℚ × MvPowerSeries Bool ℚ) =>
      e (s * K - u p) = E t
    let twist := fun p : MvPowerSeries Bool ℚ × MvPowerSeries Bool ℚ =>
      let w := swap (u p)
      swap p.2 + half = 1 + p.1 ∧ swap p.1 + half = p.2 ∧
      e (-w - s * half) = e (-x - u p) ∧
      swap p.2 * E (-w) + e (-w) * E (-s * half) * half =
        E (-x) + e (-x) * p.1 * E (-u p)
    (∀ K, swap K = K → ∃! p, solves p ∧ represents K p) ∧
    (∀ p, solves p → ∃! K, swap K = K ∧ represents K p) ∧
    (∀ p, (r4 p ∧ twist p) ↔ (solves p ∧ p.2 = swap p.1 + half)) ∧
    (∃! p, r4 p ∧ twist p) := by
  have hs : (fun z : BarNatan.R =>
      MvPowerSeries.subst (fun b : Bool => MvPowerSeries.X (!b)) z) = ⇑BarNatan.swap := by
    funext z
    rw [BarNatan.swap, MvPowerSeries.substAlgHom_apply]
    rfl
  rw [hs]
  exact ⟨BarNatan.of_parameter, BarNatan.to_parameter, BarNatan.twist_iff, BarNatan.balanced⟩
