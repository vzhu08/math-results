import AstraLive.GrowthGridExp
import AstraLive.GrowthFilterBound
import AstraLive.GrowthFilterList
import AstraLive.GrowthSum
import AstraLive.GrowthResidual

namespace NonnegativeControl
open Set Filter Topology

def controlled (S : Finset ℂ) (n : ℕ) (W R η d C : ℝ) (u : ℂ) : Prop :=
  ∀ (P : ℂ → Polynomial ℂ), (∀ z ∈ S, (P z).natDegree ≤ n) →
    ∀ f : ℝ → ℝ, (∀ t : ℝ, (f t : ℂ) = ∑ z ∈ S, Complex.exp (z*t) * (P z).eval (t:ℂ)) →
    AnalyticOnNhd ℝ f univ → (∃ t, f t ≠ 0) →
    ∀ a b : ℝ, a < b → (∀ t ∈ Icc a b, 0 ≤ f t) → Focus S P W R η d a b u →
    ∀ D : Finset ℝ, (∀ t ∈ D, t ∈ Icc a b ∧ f t = 0) →
      2*Real.pi*(D.card:ℝ) ≤ W*(b-a) + C

private lemma shifted_grid {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hn : ∃ t, f t ≠ 0)
    {a b : ℝ} (hab : a < b) (hp : ∀ t ∈ Icc a b, 0 ≤ f t)
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Icc a b ∧ f t = 0)
    (r : ℝ) {L : List ℂ} {u : ℂ} {C : ℝ}
    (hs : (L ++ [u]).Pairwise (fun a b => a.im ≤ b.im)) (hu : 0 ≤ u.im)
    (hh : ∀ ε : ℝ, ∀ᶠ M : ℕ in atTop, ∀ σ ∈ Ioo 0 ((b-a)/M),
      let δ := (b-a)/M
      let y := steps (L.map fun z => Complex.exp (δ*z))
        (fun j => ((f (a+((j:ℝ)*δ+σ)) - ε * Real.exp (r*((j:ℝ)*δ+σ)) : ℝ) : ℂ))
      (∀ i, i ≤ M-L.length → y i ≠ 0) ∧
        arcSum (rot (Complex.exp (δ*u)) y) (M-L.length) ≤ C) :
    Real.pi*(2*(D.card:ℝ)-2) ≤ (L.length:ℝ)*Real.pi + (b-a)*u.im + C := by
  classical
  let g := fun t => f (a+t)
  have hg : AnalyticOnNhd ℝ g univ := fun t _ =>
    (hf _ (mem_univ _)).comp (analyticAt_const.add analyticAt_id)
  obtain ⟨s,hs'⟩ := hn
  have hgn : ∃ t, g t ≠ 0 := ⟨s-a,by simpa [g] using hs'⟩
  have hgp : ∀ t ∈ Icc 0 (b-a), 0 ≤ g t := fun t ht =>
    hp _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let G := D.image (fun t => t-a)
  have hgD (t) (ht : t ∈ G) : t ∈ Icc 0 (b-a) ∧ g t = 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨hl,hr⟩,he⟩ := hd x hx
    exact ⟨⟨by linarith,by linarith⟩,by simpa [g] using he⟩
  have eq : G.card = D.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  rw [← eq]
  exact grid_partial_exp r (sub_pos.mpr hab) hs hu hg hgn hgp G hgD
    (Eventually.of_forall hh)

private lemma arc_scale {z c : ℂ} (hc : c ≠ 0) {M : ℕ} {C : ℝ}
    {y g : ℕ → ℂ} (he : ∀ i, rot z y i = c * g i)
    (h : (∀ i, i ≤ M → g i ≠ 0) ∧ arcSum g M ≤ C) :
    (∀ i, i ≤ M → y i ≠ 0) ∧ arcSum (rot z y) M ≤ C := by
  constructor
  · intro i hi hy
    have hh := mul_ne_zero hc (h.1 i hi)
    rw [← he,rot,hy,zero_div] at hh
    contradiction
  · simp only [arcSum,he,Complex.angle_mul_left hc]
    exact h.2

theorem one_mode (S : Finset ℂ) (n : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (u : ℂ) (hu : u ∈ S) (hu0 : 0 ≤ u.im) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧
      ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧ controlled S n W R η d C u := by
  obtain ⟨r,L,hlu,hs,hr,hk⟩ := build_filter S n u hu hu0
  obtain ⟨R,K,hR,hK,hfilter⟩ := filtered_bound L u hlu S n
  obtain ⟨η,hη,hres⟩ := residual_arc S n W K hW hK
  refine ⟨R,η,hR,hη,?_⟩
  intro d hd
  obtain ⟨C,hC,hc⟩ := hres d hd
  refine ⟨C + (L.length+2:ℝ)*Real.pi,by positivity,?_⟩
  intro P hP f hf ha hn a b hab hp foc D hD
  let V := (W-u.im)*(b-a) + C
  have H : Real.pi*(2*(D.card:ℝ)-2) ≤ (L.length:ℝ)*Real.pi + (b-a)*u.im + V := by
    refine shifted_grid ha hn hab hp D hD r hs hu0 ?_
    intro ε
    have hlim : Tendsto (fun M : ℕ => (b-a)/(M:ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with m hm
      exact div_pos (sub_pos.mpr hab) (by positivity : 0 < (m:ℝ))
    filter_upwards [hlim.eventually hfilter,eventually_gt_atTop 0] with M hδ hm
    intro σ hσ δ y
    have hd' : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
    let x := fun i : ℕ => a+((i:ℝ)*δ+σ)
    let Q := fun z => filtered L z δ (P z)
    have hx : Monotone x := by
      intro i j hij
      unfold x
      gcongr
    have hs' (i : ℕ) (hi : i ≤ M-L.length) : x i ∈ Icc a b := by
      have hl : 0 < L.length := List.length_pos_of_mem hr
      have hj : ((i:ℝ)+1) ≤ M := by exact_mod_cast (show i+1 ≤ M by omega)
      have hh := mul_le_mul_of_nonneg_right hj hd'.le
      have he : M*δ = b-a := mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0)
      have hσ' : σ < δ := hσ.2
      unfold x
      exact ⟨le_add_of_nonneg_right (add_nonneg (by positivity) hσ.1.le),by linarith⟩
    have hv := hc P Q u a b R foc ((filtered_degree _ _ _ _).trans (hP u hu))
      (fun z hz t ht => hδ z hz _ (hP z hz) t (foc.away z hz t ht))
      (M-L.length) x hx hs'
    obtain ⟨c,hc',he⟩ := filtered_sum S n u hu r L hr hk P hP f hf a ε σ δ hd'
    exact arc_scale hc' he hv
  unfold V at H
  linarith

end NonnegativeControl
