import AstraLive.GrowthSpecPair

namespace NonnegativeControl
open OscMatrix GrowthSpec

private lemma freq_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (freqSet A).Finite := by
  apply ((((liftM A).charpoly.roots.toFinset.finite_toSet).image Complex.im).insert 0).subset
  intro b hb
  rcases hb with rfl | ⟨_,a,_,hz⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨_, Multiset.mem_toFinset.mpr ((root_iff A _).mpr hz),
      by simp⟩

private lemma freq_max {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    sSup (freqSet A) ∈ freqSet A := by
  obtain ⟨a,ha,hm⟩ := Set.exists_max_image (freqSet A) id (freq_finite A) ⟨0,Or.inl rfl⟩
  have hg : IsGreatest (freqSet A) a := ⟨ha,fun b hb => hm b hb⟩
  rwa [hg.csSup_eq]

theorem width_info {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ width A ∧ ((periodicFlow A ∧ width A = 0) ∨
      (¬ periodicFlow A ∧ width A = sSup (freqSet A))) := by
  unfold width
  split
  · exact ⟨le_rfl,Or.inl ⟨by assumption,rfl⟩⟩
  · exact ⟨le_csSup (freq_finite A).bddAbove (Or.inl rfl),Or.inr ⟨by assumption,rfl⟩⟩

theorem growth_witness {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (hb : cyclicCol A B) (hw : 0 < width A) :
    ∃ (p : (Fin n → ℝ) →L[ℝ] ℝ) (a : ℝ),
      ∀ t : ℝ, p (ray A B t) = Real.exp (a*t) * (1 - Real.cos (width A*t)) := by
  have hmem : width A ∈ freqSet A := by
    rcases (width_info A).2 with ⟨_,he⟩ | ⟨_,he⟩
    · exact (hw.ne' he).elim
    · rw [he]
      exact freq_max A
  rcases hmem with he | ⟨_,a,ha,hz⟩
  · exact (hw.ne' he).elim
  obtain ⟨p,hp,hpr⟩ := normalized hn hb ha
  obtain ⟨q,hq,hqr⟩ := normalized hn hb hz
  refine ⟨Complex.reCLM.comp (p-q),a,?_⟩
  intro t
  change (p (ray A B t) - q (ray A B t)).re = _
  rw [hpr,hqr,hp,hq,mul_one,mul_one,Complex.sub_re,Complex.exp_re,Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im, mul_comm t a, mul_comm t (width A)]
  ring

theorem growth_mass {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin n → ℝ) (hb : cyclicCol A B) (h : A.det = 0) :
    ∃ p : (Fin n → ℝ) →L[ℝ] ℝ, (∀ t, p (ray A B t) = 1) ∧
      (∀ t x, p (ray A x t - x) = 0) := by
  have hd : (liftM A).det = 0 := by
    rw [OscMatrix.liftM, ← RingHom.map_det, h, map_zero]
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hz : eigen A 0 := by
    refine ⟨v,hv,fun i => ?_⟩
    rw [zero_mul]
    exact congrFun he i
  obtain ⟨p,hp,hpr⟩ := normalized hn hb hz
  refine ⟨Complex.reCLM.comp p, ?_, ?_⟩
  · intro t
    change (p (ray A B t)).re = _
    simp [hpr, hp]
  · intro t x
    change (p (ray A x t - x)).re = _
    simp [map_sub, hpr]

end NonnegativeControl
