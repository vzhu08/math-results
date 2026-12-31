import AstraLive.Basic

namespace Sharp
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable (F : X → Set Y) (x₀ : X) (y₀ : Y)

set_option maxHeartbeats 800000 in
theorem upper (ρ : ℝ) (hρ : 0 < ρ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c D u, Hole F x₀ y₀ ρ ε c D u) :
    ∃ g : X → Y, g x₀ = 0 ∧ (∀ x z : X, dist (g x) (g z) ≤ dist x z) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ρ → ∀ a : ℝ, ρ - t < a →
        ¬ Lift F x₀ y₀ (fun x => t • g x) a := by
  have scaledHoles (F : X → Set Y) (x₀ : X) (y₀ : Y) (ρ : ℝ) (hρ : 0 < ρ)
      (h : ∀ ε : ℝ, 0 < ε → ∃ c D u, Hole F x₀ y₀ ρ ε c D u) :
      ∃ (e : ℕ → ℝ) (c : ℕ → X) (D : ℕ → ℝ) (u : ℕ → Y),
        (∀ i, Hole F x₀ y₀ ρ (e i) (c i) (D i) (u i)) ∧
        (∀ r : ℝ, 0 < r → ∃ i, e i < r) ∧
        (∀ i j, i ≠ j → D i + D j ≤ dist (c i) (c j)) := by
    let P := {r : ℝ // 0 < r}
    have H (r : P) : ∃ c D u, Hole F x₀ y₀ ρ r.val c D u := h r.val r.property
    let C (r : P) : X := (H r).choose
    let R (r : P) : ℝ := (H r).choose_spec.choose
    let U (r : P) : Y := (H r).choose_spec.choose_spec.choose
    have chosen (r : P) : Hole F x₀ y₀ ρ r.val (C r) (R r) (U r) :=
      (H r).choose_spec.choose_spec.choose_spec
    let step (r : P) : P :=
      ⟨dist (C r) x₀ / 4, by linarith only [(chosen r).1, (chosen r).2.1]⟩
    let E : ℕ → P := Nat.rec (motive := fun _ => P) ⟨ρ, hρ⟩ (fun _ r => step r)
    let e (i : ℕ) := (E i).val
    let c (i : ℕ) := C (E i)
    let D (i : ℕ) := R (E i)
    let u (i : ℕ) := U (E i)
    have good (i : ℕ) : Hole F x₀ y₀ ρ (e i) (c i) (D i) (u i) := chosen (E i)
    have he (i : ℕ) : 0 < e i := (E i).property
    have hstep (i : ℕ) : e (i + 1) = dist (c i) x₀ / 4 := rfl
    have decr : Antitone e := antitone_nat_of_succ_le fun i => by
      linarith only [hstep i, (good i).2.2.1, he i]
    have small (r : ℝ) (hr : 0 < r) : ∃ i, e i < r := by
      by_contra hnone
      have low (i : ℕ) : r ≤ e i := le_of_not_gt fun hi => hnone ⟨i, hi⟩
      have bound (i : ℕ) : e i + (i : ℝ) * r ≤ ρ := by
        induction i with
        | zero =>
          have hz : e 0 = ρ := rfl
          simp [hz]
        | succ i ih =>
          change e (i + 1) + (i.succ : ℝ) * r ≤ ρ
          rw [Nat.cast_succ]
          linarith only [ih, hstep i, (good i).2.2.1, low (i + 1), hr]
      obtain ⟨i, hi⟩ := exists_nat_gt (ρ / r)
      linarith only [(div_lt_iff₀ hr).mp hi, bound i, he i]
    have sep (i j : ℕ) (hij : i < j) : D i + D j ≤ dist (c i) (c j) := by
      have hji : e j ≤ e (i + 1) := decr (Nat.succ_le_of_lt hij)
      linarith only [hji, hstep i, dist_triangle (c i) (c j) x₀,
        (good i).2.1, (good j).2.1, (good j).2.2.1, he j]
    refine ⟨e, c, D, u, good, small, ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact sep i j hij
    · rw [add_comm, dist_comm]
      exact sep j i hij

  have glueTents (x₀ : X) (c : ℕ → X) (D : ℕ → ℝ) (u : ℕ → Y)
      (hc : ∀ i, D i ≤ dist (c i) x₀) (hu : ∀ i, ‖u i‖ ≤ 1)
      (hs : ∀ i j, i ≠ j → D i + D j ≤ dist (c i) (c j)) :
      ∃ g : X → Y, g x₀ = 0 ∧ (∀ x z : X, dist (g x) (g z) ≤ dist x z) ∧
        ∀ i x, dist x (c i) < D i → g x = (D i - dist x (c i)) • u i := by
    classical
    let g (x : X) : Y := if h : ∃ i, dist x (c i) < D i then
      (D h.choose - dist x (c h.choose)) • u h.choose else 0
    have inside (i : ℕ) (x : X) (hx : dist x (c i) < D i) :
        g x = (D i - dist x (c i)) • u i := by
      have ha : ∃ k, dist x (c k) < D k := ⟨i, hx⟩
      have hi : ha.choose = i := by
        by_contra hne
        have tri := dist_triangle (c ha.choose) x (c i)
        rw [dist_comm (c ha.choose) x] at tri
        linarith only [hx, ha.choose_spec, hs _ _ hne, tri]
      simp only [g, dif_pos ha, hi]
    have outside (x : X) (hx : ¬ ∃ i, dist x (c i) < D i) : g x = 0 := by
      simp only [g, dif_neg hx]
    have scale (i : ℕ) (r : ℝ) : ‖r • u i‖ ≤ |r| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu i)
    have depth (i : ℕ) (x : X) (hx : dist x (c i) < D i) :
        ‖g x‖ ≤ D i - dist x (c i) := by
      rw [inside i x hx]
      exact le_of_le_of_eq (scale i _) (abs_of_pos (sub_pos.mpr hx))
    have toZero (x z : X) (hz : ¬ ∃ i, dist z (c i) < D i) :
        dist (g x) (g z) ≤ dist x z := by
      rw [outside z hz, dist_zero_right]
      by_cases hx : ∃ i, dist x (c i) < D i
      · obtain ⟨i, hi⟩ := hx
        have hzi : D i ≤ dist z (c i) := le_of_not_gt fun h' => hz ⟨i, h'⟩
        have tri := dist_triangle z x (c i)
        rw [dist_comm z x] at tri
        linarith only [depth i x hi, hzi, tri]
      · rw [outside x hx, norm_zero]
        exact dist_nonneg
    refine ⟨g, ?_, ?_, inside⟩
    · apply outside
      rintro ⟨i, hi⟩
      rw [dist_comm] at hi
      exact not_lt.mpr (hc i) hi
    intro x z
    by_cases hz : ∃ j, dist z (c j) < D j
    · by_cases hx : ∃ i, dist x (c i) < D i
      · obtain ⟨i, hi⟩ := hx
        obtain ⟨j, hj⟩ := hz
        by_cases hij : i = j
        · subst j
          rw [inside i x hi, inside i z hj, dist_eq_norm, ← sub_smul]
          apply (scale i _).trans
          apply abs_le.mpr
          constructor
          · linarith only [dist_triangle x z (c i)]
          · have tri := dist_triangle z x (c i)
            rw [dist_comm z x] at tri
            linarith only [tri]
        · have tri := dist_triangle (c i) x (c j)
          rw [dist_comm (c i) x] at tri
          rw [dist_eq_norm]
          apply (norm_sub_le _ _).trans
          linarith only [depth i x hi, depth j z hj, hs i j hij, tri, dist_triangle x z (c j)]
      · rw [dist_comm (g x) (g z), dist_comm x z]
        exact toZero z x hx
    · exact toZero x z hz

  obtain ⟨e, c, D, u, good, small, sep⟩ := scaledHoles F x₀ y₀ ρ hρ h
  obtain ⟨g, base, lip, inside⟩ := glueTents x₀ c D u
    (fun i => by linarith only [(good i).1, (good i).2.1])
    (fun i => (good i).2.2.2.1) sep
  refine ⟨g, base, lip, ?_⟩
  intro t ht htr a ha hl
  obtain ⟨δ, hδ, hlift⟩ := hl
  obtain ⟨i, hi⟩ := small (min δ (a - (ρ - t))) (lt_min hδ (sub_pos.mpr ha))
  obtain ⟨hδi, hai⟩ := lt_min_iff.mp hi
  obtain ⟨hD, _, hc, _, v, hv, w, hw, htest⟩ := good i
  obtain ⟨hres, hout⟩ := htest t ht htr
  have hgi : g (c i) = D i • u i := by
    simpa only [dist_self, sub_zero] using inside i (c i) (by simpa only [dist_self] using hD)
  have hr : dist w (v + t • g (c i)) < a * D i := by
    rw [hgi]
    exact hres.trans (mul_lt_mul_of_pos_right (by linarith only [hai]) hD)
  obtain ⟨z, hz, hfz⟩ := hlift (c i) w (hc.trans hδi) (hw.trans hδi) v hv (D i) hD hr
  change w - t • g z ∈ F z at hfz
  rw [inside i z hz] at hfz
  exact hout z hz hfz

end Sharp
