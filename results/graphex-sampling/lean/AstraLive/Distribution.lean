import AstraLive.Weights
import AstraLive.Atoms

noncomputable section
open Filter Topology Finset
namespace VertexSample
open Recover Atoms

private theorem unit_cut {μ : Dist} (hμ : Law μ) (m : ℕ) :
    μ (cut m (fun _ => 1)) + μ (tail m) = 1 := by
  have hf : Bdd (fun _ => 1) := ⟨fun _ _ => rfl, 1, fun _ => abs_one.le⟩
  have hg := cut_bdd (f := fun _ => 1) (C := 1) m hf.1 (fun _ => abs_one.le)
  have ht := TransferAux.tail_bdd m
  have h₁ := hμ.compare hf hg ht 1 (fun G _ => by unfold cut tail; split <;> simp)
  have h₂ := hμ.compare hg hf ht (-1) (fun G _ => by unfold cut tail; split <;> simp)
  rw [hμ.const] at h₁ h₂
  linarith

private theorem on_cut {a : ℕ → Dist} {μ : Dist} (ha : ∀ n, Law (a n)) (hμ : Law μ)
    (h : InLaw a μ) (m : ℕ) (C : ℝ) (hC : 0 < C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : Obs, InvTest f → (∀ G, |f G| ≤ C) →
      |a n (cut m f) - μ (cut m f)| ≤ ε := by
  filter_upwards [finite_part ha hμ h C hC (range m).powerset.powerset ε he] with n hn
  intro f hi hu
  apply hn _ (cut_bdd m hi hu).1
  · intro G
    unfold cut
    split
    · simpa using hC.le
    · exact hu G
  · intro G hG
    apply representatives
    by_contra! hgt
    exact hG (by simp [cut,hgt])

theorem discrete_tv {a : ℕ → Dist} {μ : Dist} (ha : ∀ n, Law (a n)) (hμ : Law μ) :
    InLaw a μ ↔ TV a μ := by
  constructor
  · intro h C hC ε he
    let δ := ε / (4*C)
    have h4 : 0 < 4*C := by linarith
    have hd : 0 < δ := div_pos he h4
    have eq : δ * (4*C) = ε := div_mul_cancel₀ _ h4.ne'
    obtain ⟨m,hm⟩ := hμ.tight δ hd
    filter_upwards [on_cut ha hμ h m 1 zero_lt_one δ hd,
      on_cut ha hμ h m C hC (ε/4) (by linarith)] with n hn hn'
    intro f hi hu
    have htail : a n (tail m) ≤ 2*δ := by
      have hp := (abs_le.mp (hn (fun _ => 1) (fun _ _ => rfl) (fun _ => abs_one.le))).1
      linarith only [unit_cut (ha n) m, unit_cut hμ m, hp, hm]
    have h₁ := (cut_cost (ha n) m hi hu).trans (mul_le_mul_of_nonneg_left htail hC.le)
    have h₂ := (cut_cost hμ m hi hu).trans (mul_le_mul_of_nonneg_left hm hC.le)
    have h₃ := hn' _ hi hu
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [eq,h₁,h₂,h₃]
  · intro h H
    exact CompleteAux.pointwise h ⟨(atom_test H).1,1,(atom_test H).2⟩

theorem one_time_discrete (a : ℕ → ℝ → Dist) (μ : ℝ → Dist)
    (ha : ∀ n, Family (a n)) (hμ : Family μ) (s : ℝ) (hs : 0 < s) :
    InLaw (fun n => a n s) (μ s) ↔ ∀ t, 0 < t → InLaw (fun n => a n t) (μ t) := by
  have eq (t : ℝ) (ht : 0 < t) :=
    discrete_tv (a := fun n => a n t) (fun n => (ha n).prob t ht) (hμ.prob t ht)
  rw [eq s hs, one_time a μ ha hμ s hs]
  exact ⟨fun h t ht => (eq t ht).mpr (h t ht), fun h t ht => (eq t ht).mp (h t ht)⟩

theorem window_events (a : ℕ → ℝ → Dist) (μ : ℝ → Dist)
    (ha : ∀ n, Family (a n)) (hμ : Family μ) (s : ℝ) (hs : 0 < s)
    (h : InLaw (fun n => a n s) (μ s)) (t : ℝ) (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : Obs, InvTest f → (∀ G, f G ∈ Set.Icc (0 : ℝ) 1) →
      |a n t f - μ t f| ≤ ε := by
  have hd := (one_time_discrete a μ ha hμ s hs).mp h t ht
  have hv := (discrete_tv (a := fun n => a n t)
    (fun n => (ha n).prob t ht) (hμ.prob t ht)).mp hd
  filter_upwards [hv 1 zero_lt_one ε hε] with n hn
  intro f hi hf
  exact hn f hi (fun G => (abs_of_nonneg (hf G).1).le.trans (hf G).2)

end VertexSample
