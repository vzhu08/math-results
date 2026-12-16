import AstraLive.OddRootValues

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
open Filter Topology
noncomputable section

variable {α : Type*} {l : Filter α} {t x y z : α → ℂ}

theorem tendsto_den {c : ℂ} (hx : Tendsto x l (𝓝 c)) :
    Tendsto (fun s => oddRunDen (x s)) l (𝓝 (oddRunDen c)) :=
  (tendsto_const_nhds.add hx).sub (hx.mul hx)

theorem tendsto_kernel {c : ℂ} (hx : Tendsto x l (𝓝 c)) (hc : oddRunDen c ≠ 0) :
    Tendsto (fun s => oddSymbol (x s)) l (𝓝 (oddSymbol c)) := by
  exact hx.div (tendsto_den hx) hc

variable (ht : Tendsto t l (𝓝 (criticalH : ℂ))) (hx : Tendsto x l (𝓝 1))
    (hy : Tendsto y l (𝓝 1)) (hz : Tendsto z l (𝓝 1))

theorem tendsto_pair (ht : Tendsto t l (𝓝 (criticalH : ℂ))) (hx : Tendsto x l (𝓝 1))
    (hy : Tendsto y l (𝓝 1)) :
    Tendsto (fun s => pairEnergy (t s) (x s) (y s)) l (𝓝 (pairEnergy (criticalH : ℂ) 1 1)) :=
  (tendsto_kernel (ht.mul hx) den_center).add
    (tendsto_kernel (ht.mul hy) den_center)

include ht hx hy in
theorem tendsto_roots :
    Tendsto (fun s => innerRoot (t s) (x s) (y s)) l (𝓝 (innerRoot (criticalH : ℂ) 1 1)) ∧
    Tendsto (fun s => outerRoot (t s) (x s) (y s)) l (𝓝 (outerRoot (criticalH : ℂ) 1 1)) := by
  have he := tendsto_pair ht hx hy
  have hg := (tendsto_const_nhds (x := (1:ℂ))).sub he
  have hs : Tendsto (fun s => reflectedSum (t s) (x s) (y s)) l
      (𝓝 (reflectedSum (criticalH : ℂ) 1 1)) :=
    (((hg.mul (((hx.mul hy).mul (ht.pow 2)).sub tendsto_const_nhds)).div (he.mul ht)
      (mul_ne_zero (by norm_num [pairEnergy_center]) criticalH_ne)).sub hx).sub hy
  have hd : Tendsto (fun s => rootDisc (t s) (x s) (y s)) l (𝓝 (rootDisc (criticalH : ℂ) 1 1)) :=
    (hs.pow 2).sub ((tendsto_const_nhds.mul hx).mul hy)
  have hpos : 0 ≤ (rootDisc (criticalH : ℂ) 1 1).re := by
    rw [rootDisc_center]
    norm_num [Complex.div_re]
  have hr := (Complex.continuousAt_sqrt (Or.inl hpos)).tendsto.comp hd
  exact ⟨(hs.add hr).div_const 2, (hs.sub hr).div_const 2⟩

include ht hx hy in
theorem eventually_pair :
    ∀ᶠ s in l, PairSafe (t s) (x s) (y s) ∧
      ‖innerRoot (t s) (x s) (y s)‖ < 1/2 ∧ 2 < ‖outerRoot (t s) (x s) (y s)‖ := by
  obtain ⟨hi, ho⟩ := tendsto_roots ht hx hy
  have he := (tendsto_pair ht hx hy).eventually_ne (by norm_num [pairEnergy_center] :
    pairEnergy (criticalH : ℂ) 1 1 ≠ 0)
  have hd := (tendsto_den (ht.mul ho)).eventually_ne den_outer_center
  have hh : ‖(criticalH : ℂ) * innerRoot (criticalH : ℂ) 1 1‖ < 1/2 := by
    rw [norm_mul]
    have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos criticalH_norm.le inner_small
      (norm_nonneg _) (by norm_num)
    exact lt_trans h (by norm_num)
  filter_upwards [he, hd, (ht.mul hi).norm.eventually (gt_mem_nhds hh),
    hi.norm.eventually (gt_mem_nhds (show ‖innerRoot (criticalH : ℂ) 1 1‖ < 1/2 by linarith [inner_small])),
    ho.norm.eventually (lt_mem_nhds (show 2 < ‖outerRoot (criticalH : ℂ) 1 1‖ by linarith [outer_large])),
    ho.eventually_ne outer_center_ne] with s h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨⟨h₁, h₃.le, h₂, h₆⟩, h₄, h₅⟩

include ht hx hy hz in
theorem eventually_waves :
    ∀ᶠ s in l, x s * y s * z s = 1 →
      ‖t s * x s‖ ≤ 1/2 → ‖t s * y s‖ ≤ 1/2 → ‖t s * z s‖ ≤ 1/2 →
      Response (t s) (symbol (t s) (x s) (y s) (z s))
        (wave (t s) (x s) (y s) (z s)) (residual (t s) (x s) (y s) (z s)) := by
  filter_upwards [ht.eventually_ne criticalH_ne,
    eventually_pair ht hx hy, eventually_pair ht hy hz, eventually_pair ht hz hx]
    with s h₀ h₁ h₂ h₃
  intro hp nx ny nz
  exact two_walls ⟨h₀, hp, nx, ny, nz, h₁.1, h₂.1, h₃.1⟩

end
end YoungRuns
