import AstraLive.GrowthGrid

namespace NonnegativeControl
open Filter Topology
namespace GridExp

private lemma steps_scale (L : List ℂ) (w c : ℂ) (x : ℕ → ℂ) :
    steps (L.map (fun a => w*a)) (fun j => c*w^j*x j) =
      fun j => c*w^L.length*w^j * steps L x j := by
  induction L generalizing c x with
  | nil => simp [steps]
  | cons z L ih =>
    have he : stepSeq (w*z) (fun j => c*w^j*x j) =
        fun j => (c*w)*w^j*stepSeq z x j := by
      funext j
      simp only [stepSeq, pow_succ]
      ring
    rw [List.map_cons, steps, he, ih, steps, List.length_cons, pow_succ]
    funext j
    ring

private lemma bound_scale {L : List ℂ} {b : ℂ} {w c : ℂ} (hw : w ≠ 0) (hc : c ≠ 0)
    {x : ℕ → ℂ} {M : ℕ} {R : ℝ}
    (h : (∀ i, i ≤ M → steps L x i ≠ 0) ∧ arcSum (rot b (steps L x)) M ≤ R) :
    let y := steps (L.map (fun a => w*a)) (fun j => c*w^j*x j)
    (∀ i, i ≤ M → y i ≠ 0) ∧ arcSum (rot (w*b) y) M ≤ R := by
  dsimp only
  rw [steps_scale]
  have hcw := mul_ne_zero hc (pow_ne_zero L.length hw)
  refine ⟨fun i hi => mul_ne_zero (mul_ne_zero hcw (pow_ne_zero i hw)) (h.1 i hi), ?_⟩
  have he : rot (w*b) (fun j => c*w^L.length*w^j * steps L x j) =
      fun j => c*w^L.length * rot b (steps L x) j := by
    funext j
    simp only [rot, mul_pow]
    rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero j hw)]
  rw [he]
  refine le_trans (le_of_eq ?_) h.2
  exact Finset.sum_congr rfl (fun i _ => Complex.angle_mul_left hcw _ _)

private lemma samples (r δ σ ε : ℝ) (f : ℝ → ℝ) :
    (fun j : ℕ => ((Real.exp (-r*((j:ℝ)*δ+σ)) * f ((j:ℝ)*δ+σ) - ε : ℝ) : ℂ)) =
      fun j : ℕ => Complex.exp ((-r:ℂ)*σ) *
        Complex.exp ((δ:ℂ)*(-r)) ^ j * ((f ((j:ℝ)*δ+σ) - ε * Real.exp (r*((j:ℝ)*δ+σ)) : ℝ) : ℂ) := by
  funext j
  have h (t : ℝ) : Real.exp (-r*t) * f t - ε =
      Real.exp (-r*t) * (f t - ε * Real.exp (r*t)) := by
    rw [mul_sub, mul_left_comm (Real.exp _ ) ε, ← Real.exp_add]
    simp
  rw [h, Complex.ofReal_mul, Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end GridExp
open GridExp

theorem grid_partial_exp (r : ℝ) {L : List ℂ} {b : ℂ} {T R : ℝ} (hT : 0 < T)
    (hs : (L ++ [b]).Pairwise (fun a b => a.im ≤ b.im)) (hb : 0 ≤ b.im)
    {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hn : ∃ t, f t ≠ 0)
    (hp : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (D : Finset ℝ)
    (hd : ∀ t ∈ D, t ∈ Set.Icc 0 T ∧ f t = 0)
    (ha : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, ∀ σ ∈ Set.Ioo 0 (T/M),
      let δ := T/M
      let y := steps (L.map fun a => Complex.exp (δ*a))
        (fun j => ((f ((j:ℝ)*δ+σ) - ε * Real.exp (r*((j:ℝ)*δ+σ)) : ℝ) : ℂ))
      (∀ i, i ≤ M-L.length → y i ≠ 0) ∧
        arcSum (rot (Complex.exp (δ*b)) y) (M-L.length) ≤ R) :
    Real.pi*(2*(D.card:ℝ)-2) ≤ (L.length:ℝ)*Real.pi + T*b.im + R := by
  let g := fun t => Real.exp (-r*t) * f t
  have hg : AnalyticOnNhd ℝ g Set.univ := fun t ht =>
    (analyticAt_const.mul analyticAt_id).rexp.mul (hf t ht)
  obtain ⟨t, ht⟩ := hn
  have hn' : ∃ t, g t ≠ 0 := ⟨t, mul_ne_zero (Real.exp_pos _).ne' ht⟩
  have hp' : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t :=
    fun t h => mul_nonneg (Real.exp_pos _).le (hp t h)
  have hd' : ∀ t ∈ D, t ∈ Set.Icc 0 T ∧ g t = 0 :=
    fun t h => ⟨(hd t h).1, by simp [g, (hd t h).2]⟩
  let F := fun a : ℂ => -(r:ℂ) + a
  have hs' : (L.map F ++ [F b]).Pairwise (fun a b => a.im ≤ b.im) := by
    change (L.map F ++ [b].map F).Pairwise _
    rw [← List.map_append, List.pairwise_map]
    simpa [F] using hs
  have hbi : (F b).im = b.im := by simp [F]
  suffices h : Real.pi*(2*(D.card:ℝ)-2) ≤ ((L.map F).length:ℝ)*Real.pi + T*(F b).im + R by
    simpa [hbi] using h
  apply grid_partial hT hs' (by rwa [hbi]) hg hn' hp' D hd'
  filter_upwards [ha] with ε hε
  filter_upwards [hε] with M hm
  intro σ hσ
  let δ := T / M
  have hmap : (L.map F).map (fun a => Complex.exp (δ*a)) =
      (L.map fun a => Complex.exp (δ*a)).map (fun a => Complex.exp ((δ:ℂ)*(-r))*a) := by
    simp [List.map_map, Function.comp_def, F, mul_add, Complex.exp_add]
  have he : Complex.exp (δ*(F b)) = Complex.exp ((δ:ℂ)*(-r))*Complex.exp (δ*b) := by
    rw [show F b = -(r:ℂ) + b from rfl, mul_add, Complex.exp_add]
  dsimp only [g]
  rw [hmap, samples, he, List.length_map]
  exact bound_scale (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (hm σ hσ)

end NonnegativeControl
