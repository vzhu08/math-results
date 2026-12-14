import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose

open Finset

namespace LucasValues

set_option maxHeartbeats 1400000 in
theorem fifth_box (T k : ℕ) (hT : k^5 * (10^5)^32 * 5 ≤ T) :
    let vals := (Icc 1 T).biUnion fun p =>
      (Icc 1 (T^2)).image fun b => p^4 + 3*p^2*b + b^2
    vals ⊆ Icc 1 (5*T^4) ∧ k*T^3 ≤ k*vals.card + T^3 := by
  have small (a : ℕ) : (a+1)^5 ≤ 10^5 * 2^a := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases h : a < 9
      · exact (Nat.pow_le_pow_left (by omega : a+1 ≤ 10) 5).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ a by omega)
      calc
        _ ≤ (2*(k+1))^5 := Nat.pow_le_pow_left (by omega) _
        _ = 2^5 * (k+1)^5 := mul_pow _ _ _
        _ ≤ 2^5 * (10^5 * 2^k) := Nat.mul_le_mul_left _ (ih k (by omega))
        _ = _ := by rw [pow_add]; ring
  have primepow (p a : ℕ) (hp : 2 ≤ p) :
      (a+1)^5 ≤ (if p < 32 then 10^5 else 1) * p^a := by
    split
    · exact (small a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
    · rename_i h
      have ha : a+1 ≤ 2^a := by
        induction a with
        | zero => simp
        | succ a ih => rw [pow_succ]; omega
      rw [one_mul]
      calc
        _ ≤ (2^a)^5 := Nat.pow_le_pow_left ha _
        _ = (2^5)^a := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ p^a := Nat.pow_le_pow_left (by omega) _
  have divbound (n : ℕ) (hn : n ≠ 0) : n.divisors.card ^ 5 ≤ (10^5)^32 * n := by
    have nt : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      exact Nat.prod_factorization_pow_eq_self hn
    rw [Nat.card_divisors hn, ← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors,
          (if p < 32 then 10^5 else 1) * p^n.factorization p :=
        Finset.prod_le_prod fun p hp =>
          primepow p _ (Nat.prime_of_mem_primeFactors hp).two_le
      _ =  (10^5)^((n.primeFactors.filter (fun p => p < 32)).card) * n := by
        rw [Finset.prod_mul_distrib, nt, ← Finset.prod_filter, prod_const]
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by positivity)
        rw [← Finset.card_range 32]
        exact Finset.card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have cap (n : ℕ) (hn : n ≠ 0) (hn' : n ≤ 5*T^4) : k * n.divisors.card ≤ T := by
    by_contra! h
    have hlt := Nat.pow_lt_pow_left h (by decide : 5 ≠ 0)
    apply (not_le.mpr hlt)
    calc
      (k * n.divisors.card)^5 = k^5 * n.divisors.card^5 := mul_pow _ _ _
      _ ≤ k^5 * ((10^5)^32 * (5*T^4)) := Nat.mul_le_mul_left _
        ((divbound n hn).trans (Nat.mul_le_mul_left _ hn'))
      _ = (k^5 * (10^5)^32 * 5) * T^4 := by ring
      _ ≤ T*T^4 := Nat.mul_le_mul_right _ hT
      _ = T^5 := by ring
  let f (p b : ℕ) := p^4 + 3*p^2*b + b^2
  let S (p : ℕ) := (Icc 1 (T^2)).image (f p)
  have square (p b : ℕ) : (3*p^2+2*b)^2 = 4 * f p b + 5*p^4 := by
    dsimp [f]
    ring
  have size (p : ℕ) : (S p).card = T^2 := by
    have hi : Set.InjOn (f p) ↑(Icc 1 (T^2)) := by
      intro b _ c _ hh
      have eq : (3*p^2+2*b)^2 = (3*p^2+2*c)^2 := by rw [square, square, hh]
      have le := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp eq.le
      have ge := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp eq.ge
      omega
    dsimp [S]
    rw [Finset.card_image_iff.mpr hi, Nat.card_Icc]
    omega
  have pair (p r : ℕ) (hp : p ≤ T) (hr : r < p) :
      k * (S p ∩ S r).card ≤ T := by
    let n := 5 * (p^4 - r^4)
    have h4 : r^4 < p^4 := Nat.pow_lt_pow_left hr (by decide)
    have hn : n ≠ 0 := by dsimp [n]; omega
    have ub : n ≤ 5*T^4 :=
      Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hp _))
    have cert : ∀ x ∈ S p ∩ S r, ∃ u v : ℕ,
        u*v = n ∧ (u+v)^2 = 4 * (4*x + 5*p^4) := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨b,_,hb⟩ := mem_image.mp hx₁
      obtain ⟨c,_,hc⟩ := mem_image.mp hx₂
      let w := 3*p^2+2*b
      let z := 3*r^2+2*c
      have hw : w^2 = 4*x + 5*p^4 := by dsimp [w]; rw [square, hb]
      have hz : z^2 = 4*x + 5*r^4 := by dsimp [z]; rw [square, hc]
      have hle : z ≤ w := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
      refine ⟨w+z, w-z, ?_, ?_⟩
      · rw [Nat.mul_sub]
        dsimp [n]
        have eq : (w+z)*w + z^2 = (w+z)*z + w^2 := by ring
        omega
      · rw [show w+z+(w-z) = 2*w by omega, mul_pow, hw]
        norm_num
    choose! u v hprod hsum using cert
    apply le_trans _ (cap n hn ub)
    apply Nat.mul_le_mul_left
    refine Finset.card_le_card_of_injOn u ?_ ?_
    · intro x hx
      exact Nat.mem_divisors.mpr ⟨⟨v x,(hprod x hx).symm⟩,hn⟩
    · intro x hx y hy he
      have hu : 0 < u x := Nat.pos_of_ne_zero fun h =>
        hn (by rw [← hprod x hx, h, zero_mul])
      have hv : v x = v y := Nat.eq_of_mul_eq_mul_left hu (by
        rw [hprod x hx, he, hprod y hy])
      have eq := hsum x hx
      rw [he, hv, hsum y hy] at eq
      omega
  let G (p : ℕ) := S p \ (Ico 1 p).biUnion S
  have residual (p : ℕ) (hp : p ∈ Icc 1 T) :
      k*T^2 ≤ k*(G p).card + T^2 := by
    have ht := (mem_Icc.mp hp).2
    have cover : k * (S p ∩ (Ico 1 p).biUnion S).card ≤ T^2 := by
      rw [Finset.inter_biUnion]
      calc
        _ ≤ k * ∑ r ∈ Ico 1 p, (S p ∩ S r).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ r ∈ Ico 1 p, k * (S p ∩ S r).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _r ∈ Ico 1 p, T := Finset.sum_le_sum fun r hr =>
          pair p r ht (mem_Ico.mp hr).2
        _ = (p-1) * T := by rw [sum_const, smul_eq_mul, Nat.card_Ico]
        _ ≤ T^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    have eq := Finset.card_sdiff_add_card_inter (S p) ((Ico 1 p).biUnion S)
    rw [size] at eq
    change (G p).card + _ = _ at eq
    have he := congrArg (k * ·) eq
    rw [mul_add] at he
    omega
  have apart : (↑(Icc 1 T) : Set ℕ).PairwiseDisjoint G := by
    intro p hp r hr hpr
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    obtain ⟨xp,np⟩ := mem_sdiff.mp hx
    obtain ⟨xr,nr⟩ := mem_sdiff.mp hy
    rcases lt_or_gt_of_ne hpr with h|h
    · exact nr (mem_biUnion.mpr ⟨p, mem_Ico.mpr ⟨(mem_Icc.mp hp).1,h⟩,xp⟩)
    · exact np (mem_biUnion.mpr ⟨r, mem_Ico.mpr ⟨(mem_Icc.mp hr).1,h⟩,xr⟩)
  change (Icc 1 T).biUnion S ⊆ Icc 1 (5*T^4) ∧
      k*T^3 ≤ k*((Icc 1 T).biUnion S).card + T^3
  constructor
  · intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hp
    obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
    apply mem_Icc.mpr
    dsimp [f]
    constructor
    · have := Nat.pow_le_pow_left hp₁ 4
      omega
    · have u := Nat.pow_le_pow_left hp₂ 4
      have v := Nat.mul_le_mul (Nat.pow_le_pow_left hp₂ 2) hb₂
      have w := Nat.pow_le_pow_left hb₂ 2
      nlinarith only [u,v,w]
  · have sub : (Icc 1 T).biUnion G ⊆ (Icc 1 T).biUnion S :=
      Finset.biUnion_mono fun _ _ => sdiff_subset
    have hsub := Nat.mul_le_mul_left k (Finset.card_le_card sub)
    rw [Finset.card_biUnion apart] at hsub
    have hs := Finset.sum_le_sum residual
    rw [sum_add_distrib, sum_const, sum_const, ← Finset.mul_sum, smul_eq_mul,
      smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hs
    nlinarith only [hs,hsub]

end LucasValues
