import AstraLive.OscAngleProof

noncomputable section
namespace NonnegativeControl
open InnerProductGeometry Filter Topology

private def preimage (z w : ℂ) : ℕ → ℂ
  | 0 => 0
  | i+1 => z * preimage z w i + w^i

private def vary (z w : ℂ) (x : ℕ → ℂ) (t : ℂ) (i : ℕ) :=
  x i + t * preimage z w i

private lemma vary_step (z w : ℂ) (x : ℕ → ℂ) (t : ℂ) (i : ℕ) :
    stepSeq z (vary z w x t) i = stepSeq z x i + t * w^i := by
  unfold stepSeq vary
  rw [preimage]
  ring

private lemma vary_twice (z w : ℂ) (x : ℕ → ℂ) (t : ℂ) :
    stepSeq w (stepSeq z (vary z w x t)) = stepSeq w (stepSeq z x) := by
  funext i
  simp only [stepSeq, vary, preimage, pow_succ]
  ring

private theorem near_ne (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ t : ℂ in 𝓝[≠] 0, a + t * b ≠ 0 := by
  by_cases ha : a = 0
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [ha,zero_add]
    exact mul_ne_zero ht (h.resolve_left (not_not.mpr ha))
  · have hc : ContinuousAt (fun t : ℂ => a + t * b) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using ha)).filter_mono nhdsWithin_le_nhds

private theorem angle_lim {a b : ℂ} {u v : ℂ → ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : Tendsto u (𝓝[≠] 0) (𝓝 a))
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 b)) :
    Tendsto (fun t => angle (u t) (v t)) (𝓝[≠] 0) (𝓝 (angle a b)) := by
  have h := continuousAt_angle (x := (a,b)) ha hb
  have hg := h.tendsto.comp (hu.prodMk_nhds hv)
  exact hg

private theorem arc_lim (M : ℕ) {x : ℕ → ℂ} {v : ℂ → ℕ → ℂ}
    (hx : ∀ i, i ≤ M → x i ≠ 0)
    (hv : ∀ i, Tendsto (fun t => v t i) (𝓝[≠] 0) (𝓝 (x i))) :
    Tendsto (fun t => arcSum (v t) M) (𝓝[≠] 0) (𝓝 (arcSum x M)) := by
  refine tendsto_finsetSum (f := fun i t => angle (v t i) (v t (i+1)))
    (a := fun i => angle (x i) (x (i+1))) (Finset.range M) ?_
  intro i hi
  have hh := Finset.mem_range.mp hi
  exact angle_lim (hx i hh.le) (hx (i+1) hh) (hv i) (hv (i+1))

theorem arc_reduce {z w : ℂ} {M : ℕ} {x : ℕ → ℂ} {R : ℝ}
    (hx : ∀ i, i ≤ M → x i ≠ 0)
    (h : ∀ y : ℕ → ℂ, (∀ i, i ≤ M-1 → y i ≠ 0) →
      stepSeq (Complex.exp w) y = stepSeq (Complex.exp w) (stepSeq (Complex.exp z) x) →
      arcSum (rot (Complex.exp w) y) (M-1) ≤ R) :
    arcSum (rot (Complex.exp z) x) M ≤ Real.pi + R + M * |w.im-z.im| := by
  let a := Complex.exp z
  let b := Complex.exp w
  let v := vary a b x
  have ht (i : ℕ) : Tendsto (fun t => rot a (v t) i) (𝓝[≠] 0) (𝓝 (rot a x i)) := by
    have hc : Continuous (fun t => rot a (v t) i) := by unfold rot v vary; fun_prop
    simpa [rot,v,vary] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({(0:ℂ)}ᶜ)))
  have ha (i) (hi : i ≤ M) : rot a x i ≠ 0 :=
    div_ne_zero (hx i hi) (pow_ne_zero _ (Complex.exp_ne_zero _))
  have hl : Tendsto (fun t => arcSum (rot a (v t)) M) (𝓝[≠] 0) (𝓝 (arcSum (rot a x) M)) := by
    exact arc_lim (v := fun t => rot a (v t)) M ha ht
  refine le_of_tendsto hl ?_
  have hv : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i ∈ Finset.range (M+1), v t i ≠ 0 := by
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    exact near_ne _ _ (.inl (hx i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  have hg : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i ∈ Finset.range (M+1), stepSeq a (v t) i ≠ 0 := by
    refine (Finset.eventually_all _).mpr fun i _ => ?_
    simp only [v, vary_step]
    exact near_ne _ _ (.inr (pow_ne_zero i (Complex.exp_ne_zero _)))
  filter_upwards [hv,hg] with t h₁ h₂
  have hd (i) (hi : i ≤ M) := h₂ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (arc_step (x := v t) (z := z) (w := w) (M := M)
    (fun i hi => h₁ i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (fun i hi => hd i hi.le)).trans
      (add_le_add_left (add_le_add_right (h _ (fun i hi => hd i (by omega))
        (vary_twice a b x t)) _) _)

end NonnegativeControl
