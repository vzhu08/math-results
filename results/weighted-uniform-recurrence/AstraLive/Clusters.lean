import AstraLive.Transport

namespace URec.Ratio

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

open URec.Annulus

/-- Any deviation from one has a subsequence in a compact disk, either
    for the sequence itself or its reciprocal. -/
theorem disk {r : ℕ → ℂ} {p : ℕ → Prop}
    (h : ∃ᶠ n in atTop, p n ∧ ‖r n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (b : ℂ), Tendsto φ atTop atTop ∧
      Tendsto (fun n => r (φ n)) atTop (𝓝 b) ∧ ∀ n, p (φ n) := by
  choose ψ hψ using frequently_atTop.mp h
  have ht : Tendsto ψ atTop atTop := tendsto_atTop_mono (f := id)
    (fun n => (hψ n).1) tendsto_id
  have hd (n : ℕ) : r (ψ n) ∈ Metric.closedBall (0:ℂ) 1 := by
    simpa [Metric.mem_closedBall] using (hψ n).2.2
  obtain ⟨b,_,φ,hi,hb⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq hd
  exact ⟨ψ ∘ φ,b,ht.comp hi.tendsto_atTop,hb,fun _ => (hψ _).2.1⟩

def unitClusters (r : ℕ → ℂ) := ∀ (φ : ℕ → ℕ) (b : ℂ), Tendsto φ atTop atTop →
  Tendsto (fun n => r (φ n)) atTop (𝓝 b) → ‖b‖ = 1

theorem squeeze_modulus (r : ℕ → ℂ) (h : unitClusters r)
    (k : unitClusters (fun n => (r n)⁻¹)) :
    Tendsto (fun n => ‖r n‖) atTop (𝓝 1) := by
  apply tendsto_def.mpr
  intro U hu
  change ∀ᶠ n in atTop, ‖r n‖ ∈ U
  by_contra fail
  have bad : ∃ᶠ n in atTop, ‖r n‖ ∉ U := by simpa [frequently_atTop] using fail
  have alt : ∃ᶠ n in atTop, (‖r n‖ ∉ U ∧ ‖r n‖ ≤ 1) ∨
      (‖r n‖ ∉ U ∧ ‖(r n)⁻¹‖ ≤ 1) := by
    apply bad.mono
    intro n hn
    rcases le_total ‖r n‖ 1 with lo|hi
    · exact Or.inl ⟨hn,lo⟩
    exact Or.inr ⟨hn,by rw [norm_inv]; exact inv_le_one_of_one_le₀ hi⟩
  rcases frequently_or_distrib.mp alt with lo|hi
  · obtain ⟨φ,b,ht,hb,hno⟩ := disk (r := r) lo
    have hn : Tendsto (fun n => ‖r (φ n)‖) atTop (𝓝 1) := by
      rw [← h φ b ht hb]
      exact hb.norm
    obtain ⟨n,hy⟩ := (hn.eventually hu).exists
    exact hno n hy
  obtain ⟨φ,b,ht,hb,hno⟩ := disk (r := fun n => (r n)⁻¹) hi
  have eq := k φ b ht hb
  have hn : Tendsto (fun n => ‖r (φ n)‖) atTop (𝓝 1) := by
    simpa [eq] using (hb.inv₀ (norm_ne_zero_iff.mp (by simp [eq]))).norm
  obtain ⟨n,hy⟩ := (hn.eventually hu).exists
  exact hno n hy

theorem quotient_clusters (T : X →L[ℂ] X) (x : X) {u v : ℕ → ℂ}
    (hu : Lag u 1) (hv : Lag v 1) (ru : WRec u T x) (rv : WRec v T x)
    (only : ∀ b : ℂ, WRec (fun _ => b) T x → ‖b‖ = 1) :
    unitClusters (fun n => v n / u n) := by
  intro φ b ht hb
  apply only
  apply transport T x hu.1 ru rv ht
  intro i j
  have one : Tendsto (fun n => v (φ n+(i+j)) / v (φ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (hv.2 (i+j)).comp ht
  have two : Tendsto (fun n => u (φ n+i) / u (φ n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (hu.2 i).comp ht
  have prod := (one.mul hb).div two one_ne_zero
  rw [one_mul,div_one] at prod
  apply prod.congr'
  filter_upwards [ht.eventually hu.1,ht.eventually hv.1,
    ((tendsto_add_atTop_nat i).comp ht).eventually hu.1] with n hn hvn hi
  change u (φ n+i) ≠ 0 at hi
  dsimp only [Function.comp_apply,Pi.div_apply,Pi.mul_apply]
  rw [← Nat.add_assoc]
  field_simp

end URec.Ratio
