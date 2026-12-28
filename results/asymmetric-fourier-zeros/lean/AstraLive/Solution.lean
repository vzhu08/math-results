import AstraLive.Windows
import AstraLive.Decay
import AstraLive.Band
import AstraLive.Wave
import AstraLive.Packet
import AstraLive.Boot
import AstraLive.Kernel

open FourierTransform Set
open scoped FourierTransform

namespace AsymmetricFourier

lemma tail_packets {L Ω : Set ℝ} {δ τ K : ℝ}
    (hd : 1 < δ) (ht : 0 < τ ∧ τ < 1) (hK : 1 ≤ K)
    (hw : ∀ a ∈ L, Nonempty (Window L Ω a δ τ K)) :
    Nonempty (Packets L Ω τ) := make_packets Band Wave hd ht hK hw

lemma tail_windows {L M : Set ℝ} (P : Plan L M)
    {U : Set ℝ} (hu : U ⊆ L) (ht : ∀ a ∈ U, P.base ≤ rad a) :
    ∀ a ∈ U, Nonempty (Window U P.Ω a P.δ P.τ P.K) := by
  intro a ha
  obtain ⟨W⟩ := P.windows a (hu ha) (ht a ha)
  exact ⟨⟨W.T,W.w,W.E,W.B,W.tpos,W.tmax,W.wpos,W.wmax,W.wmin,W.center,
    fun x hx => W.near x (hu hx),W.spacing,W.size,W.band,W.outside,W.apart⟩⟩

lemma tail_decay {U L : Set ℝ} (hu : U ⊆ L)
    (hs : Summable (fun x : L => ((rad x : ℝ)^4)⁻¹)) :
    Summable (fun x : U => ((rad x : ℝ)^4)⁻¹) := by
  have hi : Function.Injective (Set.inclusion hu) := Set.inclusion_injective hu
  refine (hs.comp_injective hi).congr ?_
  intro i
  rfl

lemma tail_interp {L M : Set ℝ} (P : Plan L M) :
    ∃ R : ℝ, ∀ g : Test, ∃ f : Test, (∀ x ∈ L, R ≤ rad x → f x = g x) ∧
      (∀ y ∈ P.Ω, 𝓕 f y = 0) := by
  let U : Set ℝ := {x | x ∈ L ∧ P.base ≤ rad x}
  have hu : U ⊆ L := fun _ h => h.1
  have hw := tail_windows P hu (fun _ h => h.2)
  have hp : Nonempty (Packets U P.Ω P.τ) := tail_packets P.delta P.small P.constant hw
  have hd : Summable (fun x : U => ((rad x : ℝ)^4)⁻¹) :=
    tail_decay hu P.decay
  have hh := interpolate (L := U) (Ω := P.Ω) (τ := P.τ) (P.countable.mono hu) hd P.small hp.some
  obtain ⟨R,hR⟩ := hh
  refine ⟨max P.base R,?_⟩
  intro g
  obtain ⟨f,hf,hz⟩ := hR g
  exact ⟨f,fun x hx ht => hf x ⟨hx,(max_le_iff.mp ht).1⟩ (max_le_iff.mp ht).2, hz⟩

lemma ready {L M : Set ℝ} (P : Plan L M) :
    ∃ F : ℕ → Test, LinearIndependent ℂ F ∧
      ∀ k, (∀ x ∈ L, F k x = 0) ∧ ∀ y ∈ M, 𝓕 (F k) y = 0 := by
  obtain ⟨R,hR⟩ := tail_interp P
  exact kernel Wave P (R := R) hR

end AsymmetricFourier

open AsymmetricFourier in
theorem AsymmetricFourier.fast_scales
    (S h : ℝ → ℝ)
    (hzero : S 0 = 0)
    (hcont : ContinuousOn S (Set.Ici 0))
    (hmono : StrictMonoOn S (Set.Ici 0))
    (hinv : ∀ u : ℝ, 0 ≤ u → 0 ≤ h u ∧ S (h u) = u)
    (hgrowth : ∀ d : ℝ, 0 < d → d < 1 →
      ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧ τ < 1 ∧
        Filter.Eventually (fun R : ℝ => S (d * h R) ≤ C * Real.rpow R τ) Filter.atTop)
    (Λ M : ℤ → ℝ)
    (hl : StrictMono Λ) (hm : StrictMono M)
    (hlp : Filter.Tendsto Λ Filter.atTop Filter.atTop)
    (hln : Filter.Tendsto Λ Filter.atBot Filter.atBot)
    (hmp : Filter.Tendsto M Filter.atTop Filter.atTop)
    (hmn : Filter.Tendsto M Filter.atBot Filter.atBot)
    (hlgap : ∃ α : ℝ, 1 / 2 < α ∧ ∃ N : ℕ, ∀ j : ℤ, N ≤ j.natAbs →
      α ≤ h |Λ j| * (Λ (j + 1) - Λ j))
    (hmgap : ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ j : ℤ, N ≤ j.natAbs →
      β ≤ S |M j| * (M (j + 1) - M j)) :
    ∃ F : ℕ → SchwartzMap ℝ ℂ, LinearIndependent ℂ F ∧
      ∀ k : ℕ, ∀ j : ℤ, F k (Λ j) = 0 ∧
        (∫ x : ℝ, Complex.exp ((-2 : ℂ) * Real.pi * Complex.I * M j * x) * F k x) = 0 := by
  have hmS := inverse_mono hmono hinv
  obtain ⟨α,ha,N,hl'⟩ := hlgap
  obtain ⟨β,hb,K,hM'⟩ := hmgap
  obtain ⟨C,hc,hL⟩ := spread_of_gap hl hl'
  obtain ⟨D,hd,hM⟩ := spread_of_gap hm hM'
  obtain ⟨z,hz,hfresh,hO⟩ := hM.extend hd hmono.monotoneOn hm hmp
  obtain ⟨H,hH,hup⟩ := inverse_growth hmono hinv hgrowth
  obtain ⟨δ,τ,B,R,hδ,hτ,hB,hw⟩ :=
    windows hmono hinv hgrowth ha (half_pos hb) hc hd hL hO hH hup
  let P : Plan (range Λ) (range M) :=
    ⟨range M ∪ range z, subset_union_left, z, fun i => Or.inr ⟨i,rfl⟩, hz, hfresh,
      fun i => hO.isolated hmono.monotoneOn (half_pos hb) hd _ (Or.inr ⟨i,rfl⟩),
      countable_range Λ, hL.finite hmS (by linarith) hc,
      decay hl hmS (by linarith) hc hH hup hL, δ, τ, B, hδ, hτ, hB, R, hw⟩
  obtain ⟨F,hF,hzero'⟩ := ready P
  refine ⟨F,hF,fun k j => ⟨(hzero' k).1 _ ⟨j,rfl⟩,?_⟩⟩
  have he := (hzero' k).2 _ (show M j ∈ range M from ⟨j,rfl⟩)
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at he
  refine Eq.trans (MeasureTheory.integral_congr_ae ?_) he
  filter_upwards with x
  rw [smul_eq_mul]
  congr 2
  push_cast
  ring
