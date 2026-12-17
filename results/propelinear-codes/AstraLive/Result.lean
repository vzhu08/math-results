import AstraLive.Solution
import AstraLive.Regular
import AstraLive.Subspace

noncomputable section
open Propelinear
namespace BinaryCube

private theorem high {n k d : ℕ} {F : Set (Set (Vec (Fin n)))}
    (hF : LinearCode n k d F) (h : n < k + (d+1)/2) (hr : (d+1)/2 ≤ k) : F.ncard ≤ 1 := by
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  intro U V hu hv
  by_contra he
  have hp := product_bound hF U hu V hv
  rw [(hF.1 U hu).2.2,(hF.1 V hv).2.2,← pow_add] at hp
  have hle := hp.trans (Nat.mul_le_mul_left _ (hF.2 U hu V hv he))
  rw [← pow_add] at hle
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show n+(k-(d+1)/2) < k+k by omega)).not_ge hle

theorem improve (n k d : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hd : 2 ≤ d) (hdk : d ≤ 2*k) (F : Set (Set (Vec (Fin n)))) (hF : LinearCode n k d F) :
    ∃ H : Set (Subgroup (Motion (Fin n))),
      Packing (origin (Fin n)) (2^k) (2^(k-(d+1)/2)) H ∧ F.ncard < H.ncard := by
  let r := (d+1)/2
  have hr : r ≤ k := by unfold r; omega
  have pos : 0 < r := by unfold r; omega
  have small : 2^(k-r) < 2^k := Nat.pow_lt_pow_right (by decide) (by omega)
  by_cases h : k+r ≤ n
  · obtain ⟨G,hG,hT,hc⟩ := translate hF
    obtain ⟨D,hd,hs,cap⟩ := Matching.add_one n k r hr h
    have hD : Packing (origin (Fin n)) (2^k) (2^(k-r)) {D} := by
      constructor
      · rintro _ (rfl : _ = D)
        exact ⟨hd,hs⟩
      intro A ha B hb he
      exact (he ((show A = D from ha).trans (show B = D from hb).symm)).elim
    obtain ⟨hp,hnc⟩ := augment _ _ _ small G {D} hG hD (by
      intro C hC E hE
      have e : E = D := hE
      subst E
      rw [support_formula _ C D (hG.1 _ hC).1 hd]
      exact Nat.mul_le_mul_right _ (cap C (hT C hC)))
    refine ⟨G ∪ {D},hp,?_⟩
    rw [hnc,hc,Set.ncard_singleton]
    exact Nat.lt_succ_self _
  have hone := high hF (lt_of_not_ge h) hr
  obtain ⟨C,D,hc,hd,sc,sd,htr⟩ := regular n hn
  obtain ⟨A,B,_,_,ha,hb,sa,sb,he⟩ := descend _ C D n k hkn hc hd sc sd htr
  have hs : Nat.card ↥(A ⊓ B) ≤ 2^(k-r) := by
    rw [he,Subgroup.card_bot]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le _)
  have hne : A ≠ B := by
    rintro rfl
    rw [inf_idem,sa] at hs
    exact small.not_ge hs
  refine ⟨{A,B},⟨?_,?_⟩,?_⟩
  · intro E hE
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hE
    rcases hE with rfl|rfl
    · exact ⟨ha,sa⟩
    exact ⟨hb,sb⟩
  · intro E hE G hG hn'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hE hG
    rcases hE with rfl|rfl <;> rcases hG with rfl|rfl
    · exact (hn' rfl).elim
    · exact hs
    · rw [inf_comm]
      exact hs
    exact (hn' rfl).elim
  rw [Set.ncard_pair hne]
  exact hone.trans_lt (by decide)

end BinaryCube
