import AstraLive.Iteration
import AstraLive.Unbounded

noncomputable section
open Filter
namespace VertexSample
open Recover

theorem maps_laws (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (r : ℕ)
    (μ : Dist) (hμ : Law μ) (hr : Ranked r μ) :
    Law (sample p μ) ∧ Ranked r (sample p μ) := by
  exact ⟨sample_law hp hp' hμ, sample_rank hr hp hp'⟩

theorem embedding (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (r : ℕ)
    (a : ℕ → Dist) (μ : Dist) (ha : ∀ n, Law (a n)) (hμ : Law μ)
    (hra : ∀ n, Ranked r (a n)) (hr : Ranked r μ) :
    TV (fun n => sample p (a n)) (sample p μ) ↔ TV a μ := by
  constructor
  · intro h
    exact near_const.mp (chain (b := fun _ => μ) ha (fun _ => hμ)
      hra (fun _ => hr) hp hp' (near_const.mpr h))
  · exact forward hp hp'

theorem closed_image (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (r : ℕ)
    (a : ℕ → Dist) (ν : Dist) (ha : ∀ n, Law (a n)) (hra : ∀ n, Ranked r (a n))
    (_hν : Law ν) (hc : TV (fun n => sample p (a n)) ν) :
    ∃ μ : Dist, Law μ ∧ Ranked r μ ∧ TV a μ ∧ Same (sample p μ) ν := by
  have c : CauchyTV a := chain ha ha hra hra hp hp' (tv_cauchy hc)
  obtain ⟨μ,hμ,ht⟩ := complete_tv ha c tail_test
  have rank : Ranked r μ := by
    apply tv_unique (a := a) _ ht
    intro C hC ε he
    filter_upwards [ht C hC ε he] with n hn
    intro f hi hu
    have hf : Bdd f := ⟨hi,C,hu⟩
    rw [← hra n f hf]
    exact hn (fun G => f (trim r G)) (TransferAux.trim_bdd r hf).1 (fun G => hu _)
  exact ⟨μ,hμ,rank,ht,tv_unique (forward hp hp' ht) hc⟩

theorem rank_criterion (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (a : ℕ → Dist) (μ : Dist) (ha : ∀ n, Law (a n)) (hμ : Law μ)
    (hc : TV (fun n => sample p (a n)) (sample p μ)) :
    TV a μ ↔ TightRank a := by
  exact remove_rank hp hp'
    (fun r b ν hb hν hrb hr => (embedding p hp hp' r b ν hb hν hrb hr).mp)
    a μ ha hμ hc

private theorem constant_tv {μ ν : Dist} (h : Same μ ν) : TV (fun _ => μ) ν := by
  intro C _ ε he
  apply Eventually.of_forall
  intro n f hi hu
  simpa only [h f ⟨hi,C,hu⟩, sub_self, abs_zero] using he.le

theorem injective (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (μ ν : Dist) (hμ : Law μ) (hν : Law ν) (h : Same (sample p μ) (sample p ν)) :
    Same μ ν := by
  have ht : TV (fun _ => μ) μ := constant_tv (fun _ _ => rfl)
  apply tv_unique ht
  apply (rank_criterion p hp hp' (fun _ => μ) ν (fun _ => hμ) hν (constant_tv h)).mpr
  exact RankAux.tv_tight_rank hμ ht

private theorem congr_tv {a b : ℕ → Dist} {μ ν : Dist}
    (ha : ∀ n, Same (a n) (b n)) (hμ : Same μ ν) : TV a μ ↔ TV b ν := by
  constructor
  · intro h C hC ε he
    filter_upwards [h C hC ε he] with n hn
    intro f hi hu
    have hf : Bdd f := ⟨hi,C,hu⟩
    rw [← ha n f hf, ← hμ f hf]
    exact hn f hi hu
  · intro h C hC ε he
    filter_upwards [h C hC ε he] with n hn
    intro f hi hu
    have hf : Bdd f := ⟨hi,C,hu⟩
    rw [ha n f hf, hμ f hf]
    exact hn f hi hu

theorem one_time (a : ℕ → ℝ → Dist) (μ : ℝ → Dist)
    (ha : ∀ n, Family (a n)) (hμ : Family μ) (s : ℝ) (hs : 0 < s) :
    TV (fun n => a n s) (μ s) ↔ ∀ t, 0 < t → TV (fun n => a n t) (μ t) := by
  refine ⟨fun h t ht => ?_, fun h => h s hs⟩
  rcases le_total t s with hts | hst
  · apply (congr_tv (fun n => (ha n).restrict t s ht hts) (hμ.restrict t s ht hts)).mp
    exact forward (div_pos ht hs) ((div_le_one hs).mpr hts) h
  · apply (embedding (s/t) (div_pos hs ht) ((div_le_one ht).mpr hst) 2 _ _
      (fun n => (ha n).prob t ht) (hμ.prob t ht)
      (fun n => (ha n).graph t ht) (hμ.graph t ht)).mp
    exact (congr_tv (fun n => (ha n).restrict s t hs hst) (hμ.restrict s t hs hst)).mpr h

end VertexSample
