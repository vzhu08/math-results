import AstraLive.GrowthCutEqual

noncomputable section
namespace NonnegativeControl.GrowthCut
open Polynomial Set

lemma choose_rate (L : Finset ℂ) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ L, ∀ w ∈ L, z.re ≠ w.re → 3*d ≤ |w.re-z.re| := by
  let S := (L ×ˢ L).image (fun zw => |zw.2.re - zw.1.re|)
  let T := insert (1 : ℝ) (S.filter (0 < ·))
  have ht : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let m := T.min' ht
  have hm : 0 < m := by
    rcases Finset.mem_insert.mp (show m ∈ T from Finset.min'_mem T ht) with h | h
    · exact h.symm ▸ one_pos
    · exact (Finset.mem_filter.mp h).2
  refine ⟨m / 3, by positivity, ?_⟩
  intro z hz w hw hne
  rw [show 3*(m/3) = m by ring]
  apply Finset.min'_le
  apply Finset.mem_insert_of_mem
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(z,w), Finset.mem_product.mpr ⟨hz,hw⟩,rfl⟩, abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))⟩

def pairCuts (P : ℂ → Polynomial ℂ) (c : ℂ → ℝ) (D : ℝ) (z w : ℂ) : Finset ℝ :=
  insert (mark P D z w) (projections (diff (c z) (P z) (P w)))

def cuts (L : Finset ℂ) (P : ℂ → Polynomial ℂ) (c : ℂ → ℝ) (D : ℝ) : Finset ℝ :=
  L.biUnion fun z => projections (P z) ∪ L.biUnion (pairCuts P c D z)

lemma card_union {ι : Type} {L : Finset ι} {f : ι → Finset ℝ} {m : ℕ}
    (h : ∀ i ∈ L, (f i).card ≤ m) : (L.biUnion f).card ≤ L.card * m := by
  refine Finset.card_biUnion_le.trans ?_
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul L _ m h

lemma card_cuts (L : Finset ℂ) (P : ℂ → Polynomial ℂ) (c : ℂ → ℝ) (D : ℝ) {n : ℕ}
    (h : ∀ z ∈ L, (P z).natDegree ≤ n) :
    (cuts L P c D).card ≤ L.card * (n + L.card * (2*n+1)) := by
  apply card_union
  intro z hz
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((projections_card _).trans (h z hz)) ?_)
  apply card_union
  intro w hw
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((projections_card _).trans (diff_degree (h z hz) (h w hw) _)) 1)

end NonnegativeControl.GrowthCut
namespace NonnegativeControl
open GrowthCut

theorem growth_cuts (L : Finset ℂ) (n : ℕ) (c : ℂ → ℝ) {R : ℝ} (hr : 0 < R) :
    ∃ (N : ℕ) (H d : ℝ), 0 < H ∧ 0 < d ∧ ∀ (P : ℂ → Polynomial ℂ),
      (∀ z ∈ L, (P z).natDegree ≤ n) → ∃ F : Finset ℝ, F.card ≤ N ∧
      ∀ a b : ℝ, a ≤ b → (∀ x ∈ F, x < a-H ∨ b+H < x) →
        (∀ z ∈ L, ∀ x ∈ Set.Icc a b, ∀ u ∈ (P z).roots, R ≤ |x-u.re|) ∧
        (∀ z ∈ L, ∀ w ∈ L, z.re = w.re → ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          (c z * weightAt P w x ≤ weightAt P z x ↔ c z * weightAt P w y ≤ weightAt P z y)) ∧
        (∀ z ∈ L, ∀ w ∈ L, z.re ≠ w.re → ∀ x ∈ Set.Icc a b, weightAt P z x ≤ weightAt P w x →
          ∀ y ∈ Set.Icc a b, weightAt P z y ≤
            (Real.exp (-d*(y-a)) + Real.exp (-d*(b-y))) * weightAt P w y) := by
  obtain ⟨d,hd,hgap⟩ := choose_rate L
  obtain ⟨D,hD,hest⟩ := poly_est n hd
  let H := max R D
  have hH : 0 < H := hr.trans_le (le_max_left _ _)
  refine ⟨L.card * (n + L.card * (2*n+1)), H, d, hH, hd, ?_⟩
  intro P hP
  refine ⟨cuts L P c D, card_cuts L P c D hP, ?_⟩
  intro a b hab avoid
  have far (z : ℂ) (hz : z ∈ L) (x) (hx : x ∈ Set.Icc a b) : Far H (P z) x := by
    intro u hu
    have hf : u.re ∈ cuts L P c D := Finset.mem_biUnion.mpr
      ⟨z,hz,Finset.mem_union.mpr (Or.inl (projection_of_root hu))⟩
    rcases avoid _ hf with h | h
    · exact le_trans (by linarith [hx.1]) (le_abs_self _)
    · exact le_trans (by linarith [hx.2]) (neg_le_abs _)
  have remote (z : ℂ) (hz : z ∈ L) (x) (hx : x ∈ Set.Icc a b) : Far D (P z) x :=
    fun u hu => (le_max_right _ _).trans (far z hz x hx u hu)
  have outside (z : ℂ) (hz : z ∈ L) (w : ℂ) (hw : w ∈ L)
      (u : ℝ) (hu : u ∈ pairCuts P c D z w) : u ∉ Set.Icc a b := by
    have hf : u ∈ cuts L P c D := Finset.mem_biUnion.mpr
      ⟨z,hz,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨w,hw,hu⟩))⟩
    rintro ⟨h₁,h₂⟩
    rcases avoid _ hf with h | h <;> linarith
  refine ⟨fun z hz x hx u hu => (le_max_left _ _).trans (far z hz x hx u hu), ?_, ?_⟩
  · intro z hz w hw he x hx y hy
    have hdiff (u : ℝ) (hu : u ∈ projections (diff (c z) (P z) (P w))) :=
      outside z hz w hw u (Finset.mem_insert_of_mem hu)
    exact ⟨const_cmp he hdiff hx hy, const_cmp he hdiff hy hx⟩
  · intro z hz w hw hne x hx hc y hy
    exact propagate hab hd hD (hest _ (hP z hz)) (hest _ (hP w hw))
      (hgap z hz w hw hne) (remote z hz) (remote w hw)
      (outside z hz w hw _ (Finset.mem_insert_self _ _)) hx hc hy

end NonnegativeControl
