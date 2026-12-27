import AstraLive.Geometry

theorem WirePlacement.strict_two_hubs
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (l m : ℕ) (hl : 0 < l)
    (w : Fin l → ℝ) (hw : ∀ i, 0 < w i)
    (ρ : Fin m → ℝ) (hr : ∀ j, 0 ≤ ρ j)
    (u v : Fin m → Fin l → Bool) :
    (∃ x y : Fin l → E, ∀ j : Fin m, ∃ a b : E,
        (∑ i, w i * (‖x i - (if u j i then a else b)‖ +
                      ‖y i - (if v j i then a else b)‖)) +
          ρ j * ‖a - b‖ < ∑ i, w i * ‖x i - y i‖) ↔
    (∃ p : Fin l → E, (∀ i, ‖p i‖ = 1) ∧
      ∀ j : Fin m, ρ j < ‖∑ i, w i •
        ((if u j i then p i else 0) - (if v j i then p i else 0))‖) := by
  classical
  constructor
  · rintro ⟨x,y,hs⟩
    choose p hp hn using fun i => WirePlacement.norming (x i - y i)
    refine ⟨p,hp,?_⟩
    intro j
    obtain ⟨a,b,hsave⟩ := hs j
    let d := fun i => (if u j i then p i else 0) - (if v j i then p i else 0)
    let V := ∑ i, w i • d i
    let C := fun i => ‖x i - (if u j i then a else b)‖ + ‖y i - (if v j i then a else b)‖
    have hproj : (∑ i, w i * ‖x i - y i‖) ≤
        (∑ i, w i * C i) + inner ℝ V (a-b) := by
      unfold V
      rw [sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [real_inner_smul_left, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (WirePlacement.project_spokes _ _ _ _ _ _ _ (hp i) (hn i)) (hw i).le
    change ρ j < ‖V‖
    by_contra! h
    have h₁ := (real_inner_le_norm V (a-b)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    exact (not_lt_of_ge (hproj.trans (add_le_add_right h₁ _))) hsave
  · rintro ⟨p,hp,hs⟩
    refine ⟨p,fun i => -p i,?_⟩
    intro j
    let W := ∑ i, w i
    have hW : 0 < W := Finset.sum_pos (fun i _ => hw i) ⟨⟨0,hl⟩,Finset.mem_univ _⟩
    let d := fun i => (if u j i then p i else 0) - (if v j i then p i else 0)
    let V := ∑ i, w i • d i
    obtain ⟨z,hz⟩ := WirePlacement.advantageous V (ρ j) W (hr j) hW (hs j)
    refine ⟨z,-z,?_⟩
    have hT : (∑ i, w i * ‖p i - -p i‖) = W * 2 := by
      unfold W
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_neg_eq_add, ← two_smul ℝ (p i), norm_smul, Real.norm_eq_abs,
        hp i, mul_one, abs_of_pos (by norm_num)]
    rw [hT]
    refine lt_of_le_of_lt (add_le_add_left ?_ _) hz
    unfold W V
    rw [Finset.sum_mul, sum_inner, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left, mul_left_comm (2 : ℝ) (w i), ← mul_sub]
    exact mul_le_mul_of_nonneg_left
      (WirePlacement.save_spokes _ _ _ _ (hp i)) (hw i).le
