import AstraLive.YoungRuns1a.Decay

namespace YoungRuns1a
open Filter Topology
noncomputable section

variable {α : Type*} {l : Filter α} {t x y z : α → ℂ}
    (ht : Tendsto t l (𝓝 (1/2))) (hx : Tendsto x l (𝓝 1))
    (hy : Tendsto y l (𝓝 1)) (hz : Tendsto z l (𝓝 1))

include ht in
theorem tendsto_waveD {v : α → ℂ} {c : ℂ} (hv : Tendsto v l (𝓝 c)) (h : runDen (1/2*c) ≠ 0) :
    Tendsto (fun s => waveD (t s) (v s)) l (𝓝 (waveD (1/2) c)) :=
  hv.div (tendsto_den (ht.mul hv)) h

include ht in
theorem tendsto_wallBound {v : α → ℂ} {c : ℂ} (hv : Tendsto v l (𝓝 c))
    (h : runDen (1/2*c) ≠ 0) :
    Tendsto (fun s => wallBound (t s) (v s)) l (𝓝 (wallBound (1/2) c)) :=
  (ht.mul (tendsto_waveD ht hv h)).norm.mul (tendsto_const_nhds.add (ht.mul hv).norm)

include ht hx hy in
theorem tendsto_ampF :
    Tendsto (fun s => ampF (t s) (x s) (y s)) l (𝓝 (ampF (1/2) 1 1)) :=
  (tendsto_waveD ht hx (by norm_num [runDen])).mul (hx.sub (tendsto_roots ht hx hy).2)

include ht hx hy in
theorem tendsto_ampC :
    Tendsto (fun s => ampC (t s) (x s) (y s)) l (𝓝 (ampC (1/2) 1 1)) :=
  (((tendsto_waveD ht hx (by norm_num [runDen])).mul
    (tendsto_waveD ht hy (by norm_num [runDen]))).mul (hy.sub hx)).div
    (tendsto_waveD ht (tendsto_roots ht hx hy).2 den_outer_center)
    (div_ne_zero outer_center_ne den_outer_center)

include ht hx hy hz in
theorem tendsto_remnantBound :
    Tendsto (fun s => remnantBound (t s) (x s) (y s) (z s)) l
      (𝓝 (remnantBound (1/2) 1 1 1)) := by
  have hi : runDen (1/2*innerRoot (1/2) 1 1) ≠ 0 := by
    rw [inner_center, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
    exact den_real_ne _
  have h₁ := tendsto_ampF ht hx hz
  have h₂ := ((tendsto_ampC ht hx hy).mul h₁).mul (tendsto_ampF ht hy hz)
  have h₃ := ((tendsto_ampF ht hx hy).mul h₁).mul (tendsto_ampC ht hy hz)
  exact (h₂.norm.mul (tendsto_wallBound ht hz (by norm_num [runDen]))).add
    (h₃.norm.mul (tendsto_wallBound ht (tendsto_roots ht hy hz).1 hi))

include ht in
theorem tendsto_waveScale :
    Tendsto (fun s => waveScale (t s)) l (𝓝 (waveScale (1/2))) :=
  ((tendsto_ampF ht tendsto_const_nhds tendsto_const_nhds).pow 3).inv₀
    (pow_ne_zero _ scale_center)

include ht hx hy hz in
theorem tendsto_residualBound :
    Tendsto (fun s => residualBound (t s) (x s) (y s) (z s)) l
      (𝓝 (residualBound (1/2) 1 1 1)) :=
  (tendsto_waveScale ht).norm.mul (((tendsto_remnantBound ht hx hy hz).add
    (tendsto_remnantBound ht hy hz hx)).add (tendsto_remnantBound ht hz hx hy))

include ht hx hy in
theorem eventually_decay : ∀ᶠ s in l, DecayingPair (t s) (x s) (y s) := by
  filter_upwards [eventually_pair ht hx hy] with s hs
  refine ⟨hs.2.1.le.trans (by norm_num), ?_⟩
  rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith [hs.2.2])]
  linarith [hs.2.2]

/-- A fixed geometric bound throughout a complex neighborhood, even off
the product-one surface. No dependence on the lattice site is hidden. -/
theorem uniform_residual :
    ∀ᶠ p : ℂ × ℂ × ℂ × ℂ in 𝓝 (1/2,1,1,1),
      ExpBound 1 (residual p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let q : ℂ × ℂ × ℂ × ℂ := (1/2,1,1,1)
  have ht := continuous_fst.tendsto q
  have hx := (continuous_fst.comp continuous_snd).tendsto q
  have hy := (continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto q
  have hz := (continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto q
  have he : residualBound (1/2) 1 1 1 < 1 := by
    simp [residualBound, remnantBound, amplitudeI, amplitudeJ, ampC, waveC]
  have hb : ‖(1/2 : ℂ)‖ < 3/4 := by norm_num
  filter_upwards [ht.norm.eventually (gt_mem_nhds hb), eventually_decay ht hx hy,
    eventually_decay ht hy hz, eventually_decay ht hz hx,
    (tendsto_residualBound ht hx hy hz).eventually (gt_mem_nhds he)] with p a b c d e
  intro i j
  exact (residual_bound a.le b c d i j).trans
    (mul_le_mul_of_nonneg_right e.le (by positivity))

end
end YoungRuns1a
