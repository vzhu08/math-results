import AstraLive.OscZero
import AstraLive.GrowthEarly
import AstraLive.GrowthSpec

namespace NonnegativeControl
open Set OscMatrix

theorem growth_rough {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Fin n → ℝ} {T : ℝ}
    (hn : 0 < n) (hb : cyclicCol A B) (p : (Fin n → ℝ) →L[ℝ] ℝ)
    (hp : admissible A B T p) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbt : b ≤ T)
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Icc a b ∧ p (ray A B t) = 0) :
    2 * (D.card : ℝ) ≤ (n:ℝ)+1 + band A * (b-a) / Real.pi := by
  classical
  obtain ⟨_,hs,han,L,hlen,hl,hΩ,hr⟩ := matrix_facts hn A B hb
  let f := fun s => p (ray A B (s+a))
  have hf : AnalyticOnNhd ℝ f univ := fun s _ =>
    (p.analyticAt _).comp ((han _ (mem_univ _)).comp (analyticAt_id.add analyticAt_const))
  have hn' : ∃ t, f t ≠ 0 := by
    by_contra! he
    apply hp.1
    apply hs
    intro s
    simpa only [f,sub_add_cancel,ray] using he (s-a)
  have hpos : ∀ t ∈ Icc 0 (b-a), 0 ≤ f t := fun t ht =>
    hp.2 _ ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hshift (ε τ σ δ : ℝ) :
      annih (L.map fun z => Complex.exp (δ*z))
        (fun j => ((f ((j:ℝ)*δ+σ) - ε*f ((j:ℝ)*δ+σ+τ) : ℝ) : ℂ)) := by
    let v := ray A B (σ+a) - ε • ray A B (σ+τ+a)
    have he (s : ℝ) : f (s+σ) - ε * f (s+σ+τ) = p ((eflow A s).mulVec v) := by
      unfold f v
      rw [add_assoc s σ a, add_assoc s σ τ, add_assoc s (σ+τ) a, ray_add A B s (σ+a),
        ray_add A B s (σ+τ+a), Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, map_smul,
        smul_eq_mul]
      rfl
    simp_rw [he]
    exact hr p v δ
  let G := D.image (fun t => t-a)
  have hG (t) (ht : t ∈ G) : t ∈ Icc 0 (b-a) ∧ f t = 0 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hd u hu
    exact ⟨⟨by linarith,by linarith⟩,by simpa [f] using h₃⟩
  have hcard : G.card = D.card := Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have h := count_zeros (sub_pos.mpr hab) hl hΩ hf hn' hpos hshift G hG
  rwa [hcard,hlen] at h

theorem width_match {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hper : ¬ periodicFlow A) {w z : ℂ} (hw : eigen A w) (hw0 : w.im = 0)
    (hz : eigen A z) (he : w.re = z.re) (hz0 : 0 ≤ z.im) : z.im ≤ width A := by
  rcases hz0.eq_or_lt with h|h
  · rw [← h]; exact (width_info A).1
  have hfin : (freqSet A).Finite := by
    apply ((((liftM A).charpoly.roots.toFinset.finite_toSet).image Complex.im).insert 0).subset
    intro b hb
    rcases hb with rfl | ⟨_,a,_,hv⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨_,Multiset.mem_toFinset.mpr ((root_iff A _).mpr hv),
        by simp⟩
  rw [width,ite_eq_right hper]
  refine le_csSup hfin.bddAbove (Or.inr ⟨h,w.re,?_,?_⟩)
  · rwa [show (w.re:ℂ) = w by apply Complex.ext <;> simp [hw0]]
  · rwa [show (w.re:ℂ) + z.im*Complex.I = z by apply Complex.ext <;> simp [he]]

end NonnegativeControl
