import AstraLive.Blocks
import AstraLive.Tail
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Finset
namespace BlockWeight

variable {𝕜 : Type} [RCLike 𝕜] {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)] {φ : ℕ → ℝ}

lemma zero_in (φ : ℕ → ℝ) (ν : ℕ ↪ ℕ) (f : ∀ j, E (ν j) →L[𝕜] 𝕜) :
    (0 : ∀ i, E i) ∈ domain φ ν f := by
  refine ⟨⟨0, zero_bounds _⟩, ?_⟩
  simp

theorem witness (w : Weight φ) {d : ℕ → ℝ} (hd : Saturates φ d)
    (ν : ℕ ↪ ℕ) (f : ∀ j, E (ν j) →L[𝕜] 𝕜) (hf : ∀ j, ‖f j‖ = 1) :
    ∃ z : ∀ i, E i, Bounds φ z 1 ∧ blockNorm φ z = 1 ∧
      distance φ z (domain φ ν f) = 1 := by
  let e (i : ℕ) := (1/2 : ℝ) ^ i
  have he : Summable e := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have he' (i : ℕ) : 0 < e i := pow_pos (by norm_num) _
  choose y hy using fun j => almost (f j) (hf j) (d j) (e j) (hd.1 j) (he' j)
  obtain ⟨z, hzy, hoff⟩ := place (E := E) ν y
  have hz : Bounds φ z 1 :=
    placed_bound w hd ν z (fun j => by rw [hzy]; exact (hy j).1) hoff
  have lower (x : ∀ i, E i) (hx : x ∈ domain φ ν f) : 1 ≤ blockNorm φ (z - x) := by
    obtain ⟨⟨b, hb⟩, hs⟩ := hx
    apply le_csInf (show {r | Bounds φ (z-x) r}.Nonempty from ⟨1+b, sub_bounds hz hb⟩)
    intro r hr
    apply tail_test w hd (he.add hs)
    intro s
    apply le_trans _ (add_le_add (direction_sum ν f hf hr s) le_rfl)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have htri := norm_le_norm_sub_add (f j (y j)) (f j (x (ν j)))
    simp only [Pi.sub_apply, map_sub, hzy]
    linarith [(hy j).2]
  have h0 := zero_in φ ν f
  have heq : blockNorm φ z = 1 :=
    le_antisymm (norm_le_bound w hz) (by simpa using lower 0 h0)
  refine ⟨z, hz, heq, ?_⟩
  let A := (fun x => blockNorm φ (z - x)) '' domain φ ν f
  have h1 : (1 : ℝ) ∈ A := ⟨0, h0, by simpa using heq⟩
  have hlo : ∀ r ∈ A, (1 : ℝ) ≤ r := by
    rintro _ ⟨x, hx, rfl⟩
    exact lower x hx
  exact le_antisymm (csInf_le ⟨1, hlo⟩ h1) (le_csInf ⟨1, h1⟩ hlo)

theorem distance_iff (w : Weight φ)
    (ν : ℕ ↪ ℕ) (f : ∀ j, E (ν j) →L[𝕜] 𝕜) (hf : ∀ j, ‖f j‖ = 1) :
    (∃ z : ∀ i, E i, Bounds φ z 1 ∧ blockNorm φ z = 1 ∧
      distance φ z (domain φ ν f) = 1) ↔ Unbounded φ := by
  constructor
  · rintro ⟨z, hz, _, hd⟩
    intro C
    by_contra! hc
    have hmem : z ∈ domain φ ν f := by
      refine ⟨⟨1,hz⟩, summable_of_sum_le (c := C) (fun _ => norm_nonneg _) ?_⟩
      intro s
      apply (direction_sum ν f hf hz s).trans
      simpa using hc s.card
    have hbb : BddBelow ((fun x => blockNorm φ (z-x)) '' domain φ ν f) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, ⟨⟨b,hb⟩,_⟩,rfl⟩
      exact le_csInf ⟨1+b, sub_bounds hz hb⟩ fun _ h => bound_nonneg w h
    have hle : distance φ z (domain φ ν f) ≤ blockNorm φ (z-z) :=
      csInf_le hbb ⟨z, hmem, rfl⟩
    rw [hd, sub_self] at hle
    exact one_pos.not_ge (hle.trans (norm_le_bound w (zero_bounds φ)))
  · intro hu
    obtain ⟨d, _, hd⟩ := all_weights w hu
    exact witness w hd ν f hf

end BlockWeight
