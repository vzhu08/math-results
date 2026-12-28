import AstraLive.Tight
import AstraLive.Cycle
import AstraLive.Peeling
import AstraLive.Stats

open Finset
noncomputable section
namespace GraphPolynomial
namespace Peel
variable {n : ℕ} {A : Mat n} {S T : Finset (Fin n)} {x y : Fin n} {e f : Pair n}

def evenValue (n k t : ℕ) : ℤ :=
  if k = 0 then 0
  else if 2*k = n ∧ t = 2*n then (-1)^(n/2)
  else (-1)^((n-k)/2) * (2 * (-1)^(k/2) - 2)

lemma iso_pins (ha : Simple A) (h : Isolate A S) (he : e ∈ within A S) :
    val A (S \ ends e) = 0 := by
  obtain ⟨x,hx,hx'⟩ := h
  have ho : x ∉ ends e := by
    intro h
    obtain ⟨y,hy,-⟩ := at_end ha he h
    rw [hx'] at hy
    exact notMem_empty _ hy
  apply val_isolate ha
  refine ⟨x,mem_sdiff.mpr ⟨hx,ho⟩,?_⟩
  exact subset_empty.mp ((nbr_mono sdiff_subset x).trans hx'.le)

lemma marked_eq (F : Finset (Pair n)) (hf : F ⊆ edges A)
    (h : ∀ e ∈ edges A, Odd (val A (univ \ ends e)) ↔ e ∈ F) : marked A = F := by
  ext e
  rw [marked,mem_filter]
  by_cases he : e ∈ edges A
  · rw [val_pin _ _ he,and_iff_right he,h e he]
  · exact iff_of_false (fun hh => he hh.1) (fun hh => he (hf hh))

lemma strict_score (ha : Simple A) (hi : ¬ Isolate A univ) (hn : ¬ Split A)
    (hs : S.Nonempty) (hp : S ≠ univ) (hd : ∀ x ∈ S, (nbr A S x).card = 2) :
    4 * S.card < ∑ e ∈ within A S, score A e := by
  obtain ⟨x,hx,y,hy,hxy⟩ := cross ha hi hn hs hp
  have hl : nbr A S x ⊂ nbr A univ x :=
    ⟨nbr_mono (subset_univ _) _, fun h =>
      hy (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hxy⟩))).1⟩
  rw [score_sum _ Subset.rfl]
  have hs' : ∑ _j ∈ S, 4 < ∑ j ∈ S, (hit (within A S) j).card * deg A j := by
    refine sum_lt_sum (fun j hj => ?_) ⟨x,hx,?_⟩
    · rw [hit_card ha hj,hd j hj,deg_eq ha]
      have ht := card_le_card (nbr_mono (A := A) (subset_univ S) j)
      rw [hd j hj] at ht
      omega
    · rw [hit_card ha hx,hd x hx,deg_eq ha]
      have ht := card_lt_card hl
      rw [hd x hx] at ht
      omega
  rwa [sum_const,smul_eq_mul,mul_comm] at hs'

lemma even_value (ha : Simple A) (hn : Even n) (hp : 0 < n)
    (hm : (edges A).card = n) (hs : ¬ Split A) :
    val A univ = evenValue n (marked A).card (∑ e ∈ marked A, score A e) := by
  by_cases hi : Isolate A univ
  · have hmark : marked A = ∅ := by
      apply marked_eq _ (empty_subset _)
      intro e he
      rw [iso_pins ha hi (by rwa [all_edges])]
      simp
    rw [val_isolate ha hi,hmark]
    simp [evenValue]
  obtain ⟨R,F,-,hF,hr,hc,hh,hv,hp'⟩ := peel ha univ
  rw [card_univ,Fintype.card_fin] at hc
  rw [all_edges] at hF hp'
  by_cases he : R = ∅
  · subst R
    rw [val_empty,mul_one] at hv
    have hmark : marked A = F := by
      apply marked_eq F hF
      intro e hed
      rw [(hp' e hed).2]
      by_cases h : e ∈ F
      · rw [ite_eq_left h]
        have ho : Odd (val A univ) := by rw [hv]; exact odd_neg_one.pow
        exact iff_of_true ho.neg h
      · simp [h,ends]
    have hsum : (∑ e ∈ F, score A e) = 2*n := by
      rw [score_sum _ (S := univ) (by rwa [all_edges])]
      have ht (x : Fin n) : (hit F x).card = 1 := by simpa using hh x (mem_univ _)
      simp_rw [ht,one_mul]
      rw [degrees ha,hm,mul_comm]
    rw [card_empty] at hc
    rw [hmark,hsum,hv,evenValue,ite_eq_right (show F.card ≠ 0 by omega),
      ite_eq_left (show 2*F.card = n ∧ 2*n = 2*n by omega),show n/2 = F.card by omega]
  rcases hr with h|h|h
  · contradiction
  · rw [val_isolate ha h,mul_zero] at hv
    have hmark : marked A = ∅ := by
      apply marked_eq _ (empty_subset _)
      intro e hed
      rw [(hp' e hed).2,hv]
      by_cases hw : e ∈ within A R
      · simp [hw,iso_pins ha h hw]
      · simp [hw]
    rw [hmark,hv]
    simp [evenValue]
  · have hne := nonempty_iff_ne_empty.mpr he
    obtain ⟨heq,hd⟩ := min_two ha hi hs hm.le hne h
    obtain ⟨hk,hcc⟩ := tight_cycle ha hi hs hm.le hne h
    have hr : Even R.card := Nat.even_iff.mpr (by have := Nat.even_iff.mp hn; omega)
    obtain ⟨hval,hpin⟩ := (cycle_values ha hk hd hcc).1 hr
    rw [hval] at hv
    have hev : Even (val A univ) := by
      rw [hv]
      exact Even.mul_left ((even_two.mul_right _).sub even_two) _
    have hmark : marked A = within A R := by
      apply marked_eq _ (filter_subset _ _)
      intro e hed
      rw [(hp' e hed).2]
      by_cases hw : e ∈ within A R
      · have hout : e ∉ F := by
          have hx := (ends_sub.mp (within_iff.mp hw).2).1
          have hzero := hh e.1 (mem_univ _)
          rw [ite_eq_left hx,card_eq_zero] at hzero
          intro hef
          have : e ∈ hit F e.1 := mem_filter.mpr ⟨hef,by simp⟩
          rw [hzero] at this
          exact notMem_empty _ this
        rw [ite_eq_right hout,ite_eq_left hw]
        exact iff_of_true (Odd.mul odd_neg_one.pow (hpin e hw)) hw
      · by_cases hf : e ∈ F
        · rw [ite_eq_left hf]
          exact iff_of_false (Int.not_odd_iff_even.mpr hev.neg) hw
        · rw [ite_eq_right hf,ite_eq_right hw]; exact iff_of_false (by simp) hw
    have hnot : ¬ (2*R.card = n ∧ (∑ e ∈ within A R, score A e) = 2*n) := by
      rintro ⟨h1,h2⟩
      have hp' : R ≠ univ := by
        intro he'
        rw [he', card_univ, Fintype.card_fin] at h1
        omega
      have := strict_score ha hi hs hne hp' hd
      omega
    rw [hmark,← heq,evenValue,ite_eq_right (show R.card ≠ 0 by omega),
      ite_eq_right hnot,show (n - R.card) / 2 = F.card by omega,hv]

end Peel
end GraphPolynomial
