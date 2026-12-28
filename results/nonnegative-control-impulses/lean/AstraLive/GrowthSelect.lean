import AstraLive.GrowthEarly
import AstraLive.GrowthWait
import AstraLive.GrowthDirection
import AstraLive.GrowthSpec

noncomputable section
namespace NonnegativeControl
open OscMatrix MeasureTheory Filter Topology
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B x y : Fin n → ℝ} {T : ℝ}

theorem growth_target (hn : 0 < n) (hb : cyclicCol A B) (ht : 0 < T)
    (hper : ¬ periodicFlow A) (p : (Fin n → ℝ) →L[ℝ] ℝ)
    (hp : admissible A B T p) (h0 : p B = 0)
    (D : Finset ℝ) (hd : ∀ t ∈ D, p (ray A B t) = 0) :
    ∃ y : Fin n → ℝ, (A.det ≠ 0 → A.mulVec y + B = 0) ∧
      (A.mulVec y + B = 0 ∨ ∃ c : ℝ, ∀ q : (Fin n → ℝ) →L[ℝ] ℝ,
        admissible A B T q → 0 < q (c • B - A.mulVec y)) ∧
      ∀ x, y = ray A x T + ∑ s ∈ D, ray A B s →
        ∀ S μ, reaches A B x y S μ → T ≤ S := by
  by_cases h : A.det = 0
  · obtain ⟨q,hq,hq'⟩ := growth_mass hn A B hb h
    obtain ⟨v,_,hk⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMaxOn
      (Set.nonempty_Icc.mpr ht.le) (ray_cont A B).norm.continuousOn
    let K := ‖ray A B v‖
    obtain ⟨y,c,hy,hc⟩ := growth_direction hn A B hb ht hper p hp h0
      (K * D.card + ‖∑ s ∈ D, ray A B s‖)
    refine ⟨y,fun hh => (hh h).elim,Or.inr ⟨c,hc⟩,?_⟩
    intro x he S μ hm
    by_contra! hlt
    rcases hy (T-S) ⟨sub_pos.mpr hlt,sub_le_self _ hm.1⟩ with hu|hu
    · exact hu.not_ge (growth_displace p hp D hd he hm hlt)
    · exact hu.not_ge (growth_distance q hq hq' D he hm hlt (fun _ hs => hk hs))
  · let y := (A⁻¹).mulVec (-B)
    have hy : A.mulVec y + B = 0 := by
      unfold y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h),
        Matrix.one_mulVec,neg_add_cancel]
    refine ⟨y,fun _ => hy,Or.inl hy,?_⟩
    intro x he S μ hm
    by_contra! hlt
    have hp' : admissible A B (T-S) p :=
      ⟨hp.1,fun s hs => hp.2 s ⟨hs.1,hs.2.trans (sub_le_self _ hm.1)⟩⟩
    have h₁ := WaitAux.wait_positive hn hb hy (sub_pos.mpr hlt) hp'
    have h₂ := growth_displace p hp D hd he hm hlt
    rw [map_sub] at h₁ h₂
    linarith

theorem growth_clocks (hn : 0 < n) (hb : cyclicCol A B) (ht : 0 < T)
    (D : Finset ℝ) (hd : ∀ t ∈ D, t ∈ Set.Icc 0 T) (h0 : (0:ℝ) ∈ D)
    (he : y = ray A x T + ∑ s ∈ D, ray A B s)
    (hy : A.mulVec y + B = 0 ∨ ∃ c : ℝ, ∀ q : (Fin n → ℝ) →L[ℝ] ℝ,
        admissible A B T q → 0 < q (c • B - A.mulVec y))
    (hm : ∀ S μ, reaches A B x y S μ → T ≤ S) :
    IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ} T ∧
    IsGLB {S : ℝ | ∃ μ, reaches A B x y S μ ∧ regularInput S μ} T := by
  have ho : T ∈ lowerBounds {S : ℝ | ∃ μ, reaches A B x y S μ} :=
    fun {S} ⟨μ,h⟩ => hm S μ h
  have hn' := growth_later hn A B hb ht D hd h0 x y he hy
  have hm' : ∀ (a : ℝ), a ∈ lowerBounds
      {S : ℝ | ∃ μ, reaches A B x y S μ ∧ regularInput S μ} → a ≤ T := by
    intro a ha
    have ht' : Tendsto (fun h : ℝ => T+h) (𝓝[>] 0) (𝓝 T) := by
      simpa using (continuousAt_id.tendsto (x := (0:ℝ))).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.const_add T
    exact ge_of_tendsto ht' (hn'.mono (fun h hh => ha hh))
  exact ⟨⟨ho, fun {a} ha => hm' a fun {S} ⟨μ,h,_⟩ => ha ⟨μ,h⟩⟩,
    ⟨fun {S} ⟨μ,h,_⟩ => hm S μ h, fun {a} ha => hm' a ha⟩⟩

end NonnegativeControl
