import AstraLive.PacketBounds

open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier
open PacketAux

theorem make_packets
    (band :
    ∀ δ : ℝ, 1 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ T : ℝ, 0 < T → ∀ E : Finset ℝ,
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ T * |x - y|) →
    ∀ a ∈ E, ∃ n : ℕ, ∃ w : Fin n → ℂ, ∃ u : Fin n → ℝ,
      (∀ j, |u j| ≤ T / 2) ∧ (∑ j, ‖w j‖) ≤ C ∧
      ∀ x ∈ E, (∑ j, w j * Complex.exp ((2 : ℂ) * Real.pi * Complex.I * u j * x)) =
        if x = a then 1 else 0)
    (wave :
    ∃ ψ : ℝ → ℂ, ψ 0 = 1 ∧
    ∃ A : ℂ, A ≠ 0 ∧
    ∃ W : ℝ → ℝ → ℝ → SchwartzMap ℝ ℂ,
    (∀ a t x : ℝ, W a t 1 x =
      Complex.exp ((2 : ℂ) * Real.pi * Complex.I * t * x) * ψ (x - a)) ∧
    (∀ t w : ℝ, 0 < w → w ≤ 1 → 𝓕 (W 0 t w) t = A) ∧
    (∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ x : ℝ, w ≤ |x - t| → 𝓕 (W a t w) x = 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ a t x : ℝ, ‖𝓕 (W a t 1) x‖ ≤ C) ∧
    (∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a t w : ℝ, 0 < w → w ≤ 1 →
      ∀ x : ℝ, (1 + w * |x - a|) ^ N * ‖W a t w x‖ ≤ C) ∧
    (∀ p k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a t w : ℝ, 0 < w → w ≤ 1 →
      SchwartzMap.seminorm ℂ p k (W a t w) ≤ C * (1 + |a| + |t| + w⁻¹) ^ q))
    {L Ω : Set ℝ} {δ τ K : ℝ} (hd : 1 < δ)
    (ht : 0 < τ ∧ τ < 1) (hK : 1 ≤ K)
    (hw : ∀ a ∈ L, Nonempty (Window L Ω a δ τ K)) :
    Nonempty (Packets L Ω τ) := by
  classical
  obtain ⟨C, hC, hband⟩ := band δ hd
  obtain ⟨ψ,hψ,A,hA,W,hvalue,hcenter,hsupport,⟨D,hD,hbound⟩,hdecay,hgrowth⟩ := wave
  let P : Family := ⟨ψ,A,W,hψ,hA,hvalue,hcenter,hsupport,D,hD,hbound,hdecay,hgrowth⟩
  have hrow (a : ℝ) (ha : a ∈ L) : Nonempty (Row L Ω a δ τ K C) := by
    obtain ⟨V⟩ := hw a ha
    obtain ⟨n,z,u,hu,hz,he⟩ := hband V.T V.tpos V.E V.spacing a V.center
    exact ⟨⟨V,n,z,u,hu,hz,he⟩⟩
  let R (a : ℝ) (ha : a ∈ L) := Classical.choice (hrow a ha)
  let f : ℝ → Test := fun a => if ha : a ∈ L then packet (R a ha) P else 0
  have he (a : ℝ) (ha : a ∈ L) : f a = packet (R a ha) P := by simp [f, ha]
  refine ⟨⟨f, ?_, ?_, ?_⟩⟩
  · intro a ha y hy
    rw [he a ha]
    exact fourier_zero (R a ha) P y hy
  · intro p k
    obtain ⟨B,hB,q,hq⟩ := growth (L := L) (Ω := Ω) (δ := δ) P hC hK ht.2 p k
    refine ⟨B,hB,q,?_⟩
    intro a ha
    rw [he a ha]
    exact hq a (R a ha)
  intro p
  obtain ⟨B,hB,hb⟩ := defect (L := L) (Ω := Ω) (δ := δ) P hC hK ht.1 p
  refine ⟨B,hB,?_⟩
  intro a ha x hx
  rw [he a ha]
  exact hb a (R a ha) x hx

end AsymmetricFourier
