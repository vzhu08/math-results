import AstraLive.StrangRate

open Filter Topology StrangDG

private theorem margin {a b r t : ℝ} (h : a + t*r ≤ b) (hr : 1/20000 < r)
    (ht : 0 < t) : -b < -a - t/20000 := by
  linarith only [h,mul_lt_mul_of_pos_left hr ht]

private theorem assemble (M : StrangDG.Field) (G K O : ℝ → StrangDG.State)
    (g : Family G) (k : Family K) (o : Family O)
    (d₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Drift t (path zeroPath t) (path G t))
    (d₂ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Kick M t (path G t) (path K t))
    (d₃ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Drift t (path K t) (path O t))
    (rate₀ : 1/20000 < rate (O 0)) :
    Valid W ∧ (∀ i a : Bool, StrangDG.charge W i a = 0) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
      ∃ g h out : StrangDG.State, Valid g ∧ Valid h ∧ Valid out ∧
        Drift t W g ∧ Kick M t g h ∧ Drift t h out ∧
        -H out < -H W - t / 20000 := by
  refine ⟨StrangDG.valid start posW, neutral, ?_⟩
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), 1/20000 < rate (O t) :=
    (rate_cont o).eventually (lt_mem_nhds rate₀)
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      ∃ a b c : StrangDG.State, Valid a ∧ Valid b ∧ Valid c ∧
        Drift t W a ∧ Kick M t a b ∧ Drift t b c ∧ -H c < -H W - t / 20000 := by
    filter_upwards [g.positive, k.positive, o.positive, d₁, d₂, d₃, hr]
      with t pg pk po hg hk ho hl ht
    have first := hg ht
    rw [start_eq] at first
    exact ⟨path G t, path K t, path O t, StrangDG.valid (g.path t) pg,
      StrangDG.valid (k.path t) pk, StrangDG.valid (o.path t) po, first, hk ht, ho ht,
      margin (supporting_bound o po) hl ht⟩
  obtain ⟨ε, hp, small⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨ε, hp, fun t ht htε => ?_⟩
  exact small (y := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htε) ht

theorem SLDGEntropy.strang_loss :
  let State := Bool → Bool → ℝ → ℝ → ℝ
  let node := fun b : Bool => (1 + (if b then 1 else -1) / Real.sqrt 3) / 2
  let shape := fun (i : Bool) (x : ℝ) => if i then 2 - 63 / 64 * x else 1 + x
  let initial : State := fun i j x _ =>
    if j then shape i x / 3 else (3 - shape i x) / 3
  let valid := fun u : State => ∀ i j : Bool,
    (∃ a b c d : ℝ, ∀ x y : ℝ, u i j x y = a + b*x + c*y + d*x*y) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < u i j x y
  let entropy := fun u : State =>
    -(∑ i : Bool, ∑ j : Bool, ∫ x in (0 : ℝ)..1,
        ∫ y in (0 : ℝ)..1, u i j x y * Real.log (u i j x y))
  let remap := fun (s : ℝ) (u w : Bool → ℝ → ℝ) =>
    let r := fun x : ℝ => if s < 0 then 1 - x else x
    |s| < 1 ∧ ∀ i : Bool, ∀ k : ℕ, k ≤ 1 →
      (∫ x in (0 : ℝ)..1, x ^ k * w i (r x)) =
        (∫ x in (0 : ℝ)..|s|, x ^ k * u (!i) (r (1 + x - |s|))) +
        (∫ x in |s|..1, x ^ k * u i (r (x - |s|)))
  let drift := fun (t : ℝ) (u w : State) => ∀ j b : Bool,
    let y := node b
    let v := if j then y else y - 1
    remap (t * v / 2) (fun i x => u i j x y) (fun i x => w i j x y)
  let charge := fun (u : State) (i a : Bool) =>
    (∑ j : Bool, ∫ y in (0 : ℝ)..1, u i j (node a) y) - 1
  ∀ M : Bool → Bool → Bool → Bool → ℝ,
    let kick := fun (t : ℝ) (u w : State) => ∀ i a : Bool,
      let e := ∑ l : Bool, ∑ c : Bool, M i a l c * charge u l c
      remap (t * e) (fun j y => u i j (node a) y) (fun j y => w i j (node a) y)
    valid initial ∧ (∀ i a : Bool, charge initial i a = 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
        ∃ g h out : State, valid g ∧ valid h ∧ valid out ∧
          drift t initial g ∧ kick t g h ∧ drift t h out ∧
          entropy out < entropy initial - t / 20000 := by
  exact fun M =>
    assemble M (driftStep zeroPath) (kickStep M (driftStep zeroPath)) (full M)
      zero_family.drift (zero_family.drift.kick M) (full_family M) (drift_exact zero_family)
      (kick_exact M zero_family.drift) (drift_exact (zero_family.drift.kick M)) (strict_rate M)
