import AstraLive.ProjectOrder
import AstraLive.Missing
import AstraLive.Diagonal

noncomputable section
namespace Kohn
open Polynomial

theorem residue_block {ι : Type} [Fintype ι] {M N : ℕ} (hM : 0 < M)
    (hN : 0 < N) (hb : ¬ M * (∏ p ∈ M.primeFactors, p) ∣ N)
    (z : ι → ℂ) (P : ι → Polynomial ℂ) (h : ∀ i, orderOf (z i) = N)
    (c : ℕ)
    (hs : ∀ x : ℕ, ¬ Nat.ModEq M x c →
      (∑ i, (P i).eval (x:ℂ) * z i^x) = 0)
    (a : ℕ) : (∑ i, (P i).eval (a:ℂ) * z i^a) = 0 := by
  by_cases ha : ¬ Nat.ModEq M a c
  · exact hs a ha
  push Not at ha
  have hn (i) : z i ^ N = 1 := by rw [← h i, pow_orderOf_eq_one]
  have step (j : ℕ) (hj : ¬ M ∣ j) :
      (∑ i, (P i).eval (a:ℂ) * z i ^ a * z i ^ j) = 0 := by
    simp only [mul_assoc, ← pow_add]
    apply on_progression hN hM z P hn
    intro r
    apply hs
    intro he
    have ht : Nat.ModEq M (a+j+M*r) (a+j) := Nat.add_modEq_left_iff.mpr (dvd_mul_right M r)
    exact hj (Nat.add_modEq_left_iff.mp (ht.symm.trans (he.trans ha.symm)))
  by_cases hm : M ∣ N
  · obtain ⟨p,hp,hd,hr⟩ := missing hM hN hm hb
    let F := fun j => ∑ i, (P i).eval (a:ℂ) * z i ^ a * z i ^ ((N/p)*j)
    have h0 : (∑ j ∈ Finset.range p, F j) = 0 := by
      unfold F
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.mul_sum,block_sum hN hp hd (h i),mul_zero]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)] at h0
    · simpa [F] using h0
    · intro j hj hne
      exact step _ (hr j (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hj))
  · simpa only [hn,mul_one] using step N hm

theorem residue_vanish {g : ℕ → ℕ → ℂ} {c : ℕ} (_hc : 0 < c)
    (hz : ∀ a b, 0 < a → a < c → g a b = 0)
    (hsk : ∀ a b, g a b = -g b a) (hp : Pattern g c)
    (a : ℕ) (h : ¬ Nat.ModEq (2*c) a c) : g a 0 = 0 := by
  by_cases h0 : a = 0
  · subst a
    exact add_self_eq_zero.mp (by rw [← sub_neg_eq_add,← hsk,sub_self])
  by_cases hl : a < c
  · exact hz a _ (Nat.pos_of_ne_zero h0) hl
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
  have hd : ¬ 2*c ∣ p := fun hd => h (by rw [add_comm]; exact Nat.add_modEq_left_iff.mpr hd)
  simp [hp p 0,hd]

theorem layer_zero {g : ℕ → ℕ → ℂ} {c : ℕ} (_hc : 0 < c)
    (hz : ∀ a b, 0 < a → a < c → g a b = 0)
    (hsk : ∀ a b, g a b = -g b a) (hp : Pattern g c) (hr : ∀ a, g a 0 = 0)
    (a b : ℕ) : g a b = 0 := by
  by_cases h0 : a = 0
  · subst a
    rw [hsk,hr,neg_zero]
  by_cases hl : a < c
  · exact hz a _ (Nat.pos_of_ne_zero h0) hl
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
  simp [hp p b,hr]

end Kohn
