import AstraLive.Common
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier

namespace Kernel

def checkF (x : ℝ) : Test →ₗ[ℂ] ℂ where
  toFun := fun g => 𝓕 g x
  map_add' := by
    intro g h
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ (g+h), map_add, add_apply]
    rfl
  map_smul' := by
    intro r g
    rw [fourier_smul, smul_apply]
    rfl

lemma independent {F : ℕ → Test} (u : ℕ → ℝ)
    (hd : ∀ k, checkF (u k) (F k) ≠ 0)
    (ho : ∀ k m, k ≠ m → checkF (u k) (F m) = 0) : LinearIndependent ℂ F := by
  refine linearIndependent_iff'.mpr fun s g hg k hk => ?_
  have he := congrArg (checkF (u k)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem k hk, map_smul, smul_eq_mul] at he
  · exact (mul_eq_zero.mp he).resolve_right (hd k)
  · intro m _ hmk
    rw [map_smul, ho k m hmk.symm, smul_zero]

-- Restriction to a finite set of samples has a nontrivial kernel on any
-- collection with more coefficients than samples.
lemma dependence {I : Type} [Fintype I] (x : I → ℝ)
    (v : Fin (Fintype.card I + 1) → Test) :
    ∃ c : Fin (Fintype.card I + 1) → ℂ,
      (∀ i, ∑ j, c j * v j (x i) = 0) ∧ ∃ j, c j ≠ 0 := by
  let b := fun j i => v j (x i)
  have h : ¬ LinearIndependent ℂ b := by
    intro hi
    have hs := hi.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_pi] at hs
    omega
  obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨c, fun i => ?_, hne⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc i

variable {L M : Set ℝ}

/-- Isolate one added frequency, then remove all the large spatial samples. -/
lemma coordinate (P : Plan L M) {R : ℝ}
    (interp : ∀ g : Test, ∃ f : Test, (∀ x ∈ L, R ≤ rad x → f x = g x) ∧
      (∀ y ∈ P.Ω, 𝓕 f y = 0))
    {A : ℂ} (hA : A ≠ 0) (W : ℝ → ℝ → ℝ → Test)
    (hW : ∀ t w : ℝ, 0 < w → w ≤ 1 → 𝓕 (W 0 t w) t = A)
    (hs : ∀ a t w : ℝ, 0 < w → w ≤ 1 → ∀ y : ℝ, w ≤ |y - t| → 𝓕 (W a t w) y = 0)
    (i : ℕ) :
    ∃ g : Test, (∀ x ∈ L, R ≤ rad x → g x = 0) ∧
      ∀ y ∈ P.Ω, checkF y g = if y = P.z i then 1 else 0 := by
  obtain ⟨r, hr, hi⟩ := P.isolated i
  let w := min 1 r
  have hw : 0 < w := lt_min zero_lt_one hr
  have hw' : w ≤ 1 := min_le_left _ _
  let g := A⁻¹ • W 0 (P.z i) w
  obtain ⟨f, hfx, hfy⟩ := interp g
  refine ⟨g - f, fun x hx hR => ?_, fun y hy => ?_⟩
  · rw [sub_apply, hfx x hx hR, sub_self]
  · change 𝓕 (g - f) y = _
    rw [fourier_sub, sub_apply, hfy y hy, sub_zero]
    unfold g
    rw [fourier_smul, smul_apply, smul_eq_mul]
    split
    · next h => rw [h, hW _ _ hw hw', inv_mul_cancel₀ hA]
    · next h => rw [hs _ _ _ hw hw' y ((min_le_right _ _).trans (hi y hy h)), mul_zero]

end Kernel

open Kernel in
theorem kernel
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
    {L M : Set ℝ} (P : Plan L M) {R : ℝ}
    (interp : ∀ g : Test, ∃ f : Test, (∀ x ∈ L, R ≤ rad x → f x = g x) ∧
      (∀ y ∈ P.Ω, 𝓕 f y = 0)) :
    ∃ F : ℕ → Test, LinearIndependent ℂ F ∧
      ∀ k, (∀ x ∈ L, F k x = 0) ∧ ∀ y ∈ M, 𝓕 (F k) y = 0 := by
  classical
  obtain ⟨_, _, _, hA, W, _, hW, hs, _⟩ := wave
  choose g htail hfreq using coordinate P interp hA W hW hs
  let I := {x : ℝ | x ∈ L ∧ rad x ≤ R}
  let : Fintype I := (P.finite R).fintype
  let J := Fin (Fintype.card I + 1)
  -- Each block has its own extra frequencies. One nonzero coefficient
  -- in each linear relation supplies a frequency detecting only that block.
  let n := fun (k : ℕ) (j : J) => Nat.pair k j.val
  choose c hc hn using fun k : ℕ =>
    dependence (fun x : I => (x : ℝ)) (fun j : J => g (n k j))
  choose idx hidx using hn
  let F := fun k => ∑ j : J, c k j • g (n k j)
  let u := fun k => P.z (n k (idx k))
  refine ⟨F, independent u (fun k => ?_) (fun k m hkm => ?_), fun k => ⟨?_, ?_⟩⟩
  · unfold F
    rw [map_sum, Finset.sum_eq_single_of_mem (idx k) (Finset.mem_univ _)]
    · rw [map_smul, hfreq _ _ (P.extra _)]
      simpa [u] using hidx k
    · intro j _ hj
      have hz : P.z (n k (idx k)) ≠ P.z (n k j) := by
        apply P.distinct.ne
        exact fun h => hj (Fin.ext (Nat.pair_eq_pair.mp h).2.symm)
      rw [map_smul, hfreq _ _ (P.extra _)]
      simp [hz]
  · unfold F
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hz : P.z (n k (idx k)) ≠ P.z (n m j) := P.distinct.ne fun h => hkm (Nat.pair_eq_pair.mp h).1
    rw [map_smul, hfreq _ _ (P.extra _)]
    simp [hz]
  · intro x hx
    unfold F
    rw [sum_apply]
    rcases le_total R (rad x) with h | h
    · exact Finset.sum_eq_zero fun j _ => by rw [smul_apply, htail _ x hx h, smul_zero]
    · simpa only [smul_apply, smul_eq_mul] using hc k (⟨x, hx, h⟩ : I)
  · intro y hy
    change checkF y (F k) = 0
    unfold F
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hy' : y ≠ P.z (n k j) := fun e => P.fresh _ (e ▸ hy)
    rw [map_smul, hfreq _ _ (P.original hy)]
    simp [hy']

end AsymmetricFourier
