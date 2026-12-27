import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators

open Finset

noncomputable section
namespace PrivateRank

variable {p n m : ℕ} [hp : Fact (Nat.Prime p)]

def active (c : Fin m → ZMod p) : Finset (Fin m) := univ.filter (fun t => c t ≠ 0)

def encode (c : Fin m → ZMod p) (v : Fin m → Fin n → ZMod p)
    (y : Fin n → ZMod p) (t : ↥(active c)) : ZMod p := ∑ j, v t j * y j

lemma same_image (c : Fin m → ZMod p) (u v : Fin m → Fin n → ZMod p)
    {y z : Fin n → ZMod p} (h : encode c v y = encode c v z) (i : Fin n) :
    (∑ j, (∑ t, c t * u t i * v t j) * y j) =
    (∑ j, (∑ t, c t * u t i * v t j) * z j) := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [sum_comm, sum_comm (f := fun j t => c t * (u t i * (v t j * z j)))]
  apply sum_congr rfl
  intro t _
  by_cases ht : c t = 0
  · simp [ht]
  have hh := congrFun h ⟨t, mem_filter.mpr ⟨mem_univ t, ht⟩⟩
  simp only [← Finset.mul_sum]
  exact congrArg (fun r => c t * (u t i * r)) hh

lemma full (c : Fin m → ZMod p) (u v : Fin m → Fin n → ZMod p)
    (D : ZMod p) (unit : D ≠ 0) (x : ZMod p)
    (form : ∀ i j, (∑ t, c t * u t i * v t j) =
      (if i = j then D else 0) + x * (if i.val = j.val + 1 then D else 0)) :
    n ≤ (active c).card := by
  have inj : Function.Injective (encode c v) := by
    intro y z h
    suffices ∀ k, ∀ i : Fin n, i.val = k → y i = z i by
      exact funext (fun i => this _ i rfl)
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hi
      have eq := same_image c u v h i
      simp only [form, add_mul, Finset.sum_add_distrib] at eq
      have aux :
          (∑ j : Fin n, x * (if i.val = j.val + 1 then D else 0) * y j) =
          (∑ j : Fin n, x * (if i.val = j.val + 1 then D else 0) * z j) := by
        apply sum_congr rfl
        intro j _
        by_cases hj : i.val = j.val + 1
        · rw [ih j.val (by omega) j rfl]
        simp [hj]
      rw [aux] at eq
      have h0 := add_right_cancel eq
      apply mul_left_cancel₀ unit
      simpa [ite_mul] using h0
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h

lemma shift (hn : 2 ≤ n) (c : Fin m → ZMod p) (u v : Fin m → Fin n → ZMod p)
    (D : ZMod p) (unit : D ≠ 0)
    (form : ∀ i j, (∑ t, c t * u t i * v t j) =
      (if i.val = j.val + 1 then D else 0)) :
    n ≤ (active c).card + 1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let f (y : Fin n → ZMod p) := (encode c v y, y last)
  have inj : Function.Injective f := by
    intro y z h
    funext i
    by_cases hi : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hi⟩
      have eq := same_image c u v (congrArg Prod.fst h) j
      have he (t : Fin n) : j.val = t.val + 1 ↔ i = t := by
        simp only [j, Nat.succ_inj, Fin.ext_iff]
      apply mul_left_cancel₀ unit
      simpa [form, he, ite_mul] using eq
    have hlast : i = last := by apply Fin.ext; change i.val = n - 1; omega
    rw [hlast]
    exact congrArg Prod.snd h
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    ZMod.card, ← pow_succ] at h
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp h

lemma count_one (a b : ZMod p) :
    (∑ x : ZMod p, if a + x * b ≠ 0 then 1 else 0 : ℕ) +
      (if b ≠ 0 then 1 else 0) ≤ p := by
  rw [← card_filter]
  by_cases hb : b = 0
  · rw [ite_eq_right (not_not.mpr hb), add_zero]
    simpa only [card_univ, ZMod.card] using
      card_filter_le (univ : Finset (ZMod p)) (fun x => a + x * b ≠ 0)
  have hsub : univ.filter (fun x : ZMod p => a + x * b ≠ 0) ⊂ univ := by
    refine ⟨filter_subset _ _, fun he => ?_⟩
    have hh := (mem_filter.mp (he (mem_univ (-a * b⁻¹)))).2
    exact hh (by rw [mul_assoc, inv_mul_cancel₀ hb, mul_one, add_neg_cancel])
  rw [ite_eq_left hb]
  simpa only [card_univ, ZMod.card] using Nat.succ_le_of_lt (card_lt_card hsub)

theorem conclude (hn : 2 ≤ n) (D : ZMod p) (unit : D ≠ 0)
    (a b : Fin m → ZMod p) (u v : Fin m → Fin n → ZMod p)
    (first : ∀ i j, (∑ t, a t * u t i * v t j) = if i = j then D else 0)
    (second : ∀ i j, (∑ t, b t * u t i * v t j) =
      if i.val = j.val + 1 then D else 0) :
    (p + 1) * n ≤ p * m + 1 := by
  let c := fun x t => a t + x * b t
  have hfin (x : ZMod p) : n ≤ (active (c x)).card := by
    apply full _ u v D unit x
    intro i j
    rw [← first i j, ← second i j, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    dsimp [c]
    ring
  have h₁ : p * n ≤ ∑ x, (active (c x)).card := by
    simpa only [sum_const, card_univ, ZMod.card, smul_eq_mul] using
      sum_le_sum (s := univ) (fun x _ => hfin x)
  have h₂ : (∑ x, (active (c x)).card) + (active b).card ≤ p * m := by
    simp only [active, card_filter]
    rw [sum_comm, ← sum_add_distrib]
    simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm m p] using
      sum_le_sum (s := univ) (fun t _ => count_one (a t) (b t))
  have h₃ := shift hn b u v D unit second
  rw [add_mul, one_mul]
  omega

end PrivateRank
end
