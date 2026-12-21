import AstraLive.Laws
import AstraLive.Kernel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

noncomputable section
namespace VertexSample
open Finset

namespace TransferAux

variable {p : ℝ}

theorem mono (hp : 0 < p) (hp' : p ≤ 1) (G : Graph) (f g : Obs)
    (h : ∀ S, f (induced G S) ≤ g (induced G S)) : K p f G ≤ K p g G :=
  sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (h S)
    (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hp') _))

theorem linear (p c : ℝ) (G : Graph) (g h : Obs) :
    K p (fun H => g H + c * h H) G = K p g G + c * K p h G := by
  unfold K
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  ring

theorem order_le (G : Graph) (S : Finset ℕ) :
    (verts (induced G S)).card ≤ (verts G).card :=
  card_le_card (biUnion_subset_biUnion_of_subset_left id (filter_subset _ _))

end TransferAux

theorem K_bound {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (f : Obs) (C : ℝ) (hf : ∀ G, |f G| ≤ C) (G : Graph) : |K p f G| ≤ C := by
  refine abs_le.mpr ⟨?_,?_⟩
  · exact (K_const p (-C) G).symm.le.trans
      (TransferAux.mono hp hp' G (fun _ => -C) f fun S => (abs_le.mp (hf _)).1)
  · exact (TransferAux.mono hp hp' G f (fun _ => C)
      fun S => (abs_le.mp (hf _)).2).trans (K_const p C G).le

theorem tail_test (m : ℕ) : Test (tail m) := by
  constructor
  · intro σ G
    unfold tail
    rw [order_inv]
  · intro G
    unfold tail
    split <;> simp

namespace TransferAux

theorem K_bdd {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {f : Obs} (hf : Bdd f) :
    Bdd (K p f) := by
  obtain ⟨hi,C,hC⟩ := hf
  exact ⟨K_inv p hi,C,K_bound hp hp' f C hC⟩

theorem tail_bdd (m : ℕ) : Bdd (tail m) :=
  ⟨(tail_test m).1,1,(tail_test m).2⟩

theorem trim_bdd (r : ℕ) {f : Obs} (hf : Bdd f) :
    Bdd (fun G => f (trim r G)) := by
  obtain ⟨hi,C,hC⟩ := hf
  refine ⟨?_,C,fun G => hC _⟩
  intro σ G
  simp only [trim_inv, hi σ]

end TransferAux

theorem sample_law {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {μ : Dist} (hμ : Law μ) : Law (sample p μ) := by
  constructor
  · intro c
    unfold sample
    rw [show K p (fun _ => c) = (fun _ => c) from funext (K_const p c), hμ.const]
  · intro f g h hf hg hh c hcomp
    refine hμ.compare (TransferAux.K_bdd hp hp' hf) (TransferAux.K_bdd hp hp' hg)
      (TransferAux.K_bdd hp hp' hh) c ?_
    intro G hG
    rw [← TransferAux.linear]
    exact TransferAux.mono hp hp' G _ _ fun S =>
      hcomp _ (fun hempty => hG (mem_filter.mp hempty).1)
  · intro ε hε
    obtain ⟨m,hm⟩ := hμ.tight ε hε
    have ht := TransferAux.tail_bdd m
    have hle : ∀ G, K p (tail m) G ≤ tail m G := by
      intro G
      refine le_trans (TransferAux.mono hp hp' G (tail m) (fun _ => tail m G) ?_)
        (K_const p _ G).le
      intro S
      have h := TransferAux.order_le G S
      unfold tail
      split
      · rename_i hi
        rw [ite_eq_left (hi.trans_le h)]
      · split <;> simp
    have h := hμ.compare (TransferAux.K_bdd hp hp' ht) ht ht 0
      (fun G _ => by simpa using hle G)
    refine ⟨m,le_trans ?_ hm⟩
    simpa [sample] using h

namespace TransferAux

/-- For a graph of order n the sampled order is at most m plus n times
the indicator of exceeding m. Compare this with expected survival. -/
theorem tail_row {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (r m M : ℕ)
    (hM : (m : ℝ) < M * (p^r / 2)) (G : Graph) (hG : rankLE r G) :
    (p^r / 2) * tail M G ≤ K p (tail m) G := by
  by_cases h : M < (verts G).card
  · let n : ℝ := (verts G).card
    have hn : (M : ℝ) < n := Nat.cast_lt.mpr h
    have hn0 : 0 < n := (Nat.cast_nonneg M).trans_lt hn
    have hnlarge : (m : ℝ) < n * (p^r / 2) :=
      hM.trans (mul_lt_mul_of_pos_right hn (half_pos (pow_pos hp r)))
    have hmean : p^r * n ≤ (m : ℝ) + n * K p (tail m) G := by
      refine (K_survive p hp hp' r G hG).trans ?_
      rw [← K_const p (m : ℝ) G, ← linear]
      refine TransferAux.mono hp hp' G _ _ ?_
      intro S
      unfold tail
      split
      · rw [mul_one]
        exact (Nat.cast_le.mpr (order_le G S)).trans
          (le_add_of_nonneg_left (Nat.cast_nonneg m))
      · rename_i hsmall
        rw [mul_zero, add_zero]
        exact Nat.cast_le.mpr (le_of_not_gt hsmall)
    rw [show tail M G = 1 by simp [tail,h],mul_one]
    apply le_of_mul_le_mul_left _ hn0
    linarith only [hmean,hnlarge]
  · rw [show tail M G = 0 by simp [tail,h],mul_zero]
    refine (K_const p 0 G).symm.le.trans (TransferAux.mono hp hp' G _ _ ?_)
    intro S
    unfold tail
    split <;> simp

end TransferAux

theorem lift_tail {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (r m : ℕ) :
    ∃ M : ℕ, ∀ μ : Dist, Law μ → Ranked r μ →
      (p^r / 2) * μ (tail M) ≤ sample p μ (tail m) := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((m : ℝ) / (p^r / 2))
  have hM' := (div_lt_iff₀ (half_pos (pow_pos hp r))).mp hM
  refine ⟨M,?_⟩
  intro μ hμ hr
  have hT := TransferAux.tail_bdd M
  have hK := TransferAux.K_bdd hp hp' (TransferAux.tail_bdd m)
  have hzero : Bdd (fun _ => 0) :=
    ⟨fun _ _ => rfl,0,fun _ => (abs_zero : |(0 : ℝ)| = 0).le⟩
  have h : μ (fun _ => 0) ≤ project r μ (K p (tail m)) +
      -(p^r / 2) * project r μ (tail M) := by
    refine hμ.compare hzero (TransferAux.trim_bdd r hK) (TransferAux.trim_bdd r hT) _ ?_
    intro G _
    have hG : rankLE r (trim r G) := fun _ he => (mem_filter.mp he).2
    rw [neg_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (TransferAux.tail_row hp hp' r m M hM' _ hG)
  rw [hμ.const, hr _ hK, hr _ hT, neg_mul, ← sub_eq_add_neg] at h
  exact sub_nonneg.mp h

end VertexSample
