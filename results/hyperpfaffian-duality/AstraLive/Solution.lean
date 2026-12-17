import AstraLive.Defs

open Finset
namespace Complementary

theorem check_types :
    valid types = true ∧ valid dual = true ∧
    inversions types.flatten = 482 ∧ inversions dual.flatten = 1208 ∧
    laplace types = 256 ∧ laplace dual = 256 := by
  decide +kernel

private theorem combine {α : Type} [Fintype α] [DecidableEq α]
    (p q r : Equiv.Perm α) :
    orient p q * orient q r = orient p r := by
  unfold orient
  rw [← map_mul, mul_assoc, mul_inv_cancel_left]

private theorem reverse_sign {α : Type} [Fintype α] [DecidableEq α]
    (p q : Equiv.Perm α) :
    orient p q = orient q p := by
  unfold orient
  rw [← Equiv.Perm.sign_inv (p⁻¹ * q), mul_inv_rev, inv_inv]

theorem sign_conversion {α β : Type} [Fintype α] [DecidableEq α]
    (u : Finset β) (a b c d e f : β → Equiv.Perm α) (h : ℕ)
    (hbc : ∀ i ∈ u, orient (b i) (c i) = 1)
    (hde : ∀ i ∈ u, orient (d i) (e i) = 1)
    (haf : ∀ i ∈ u, (orient (a i) (f i) : ℤ) = (-1 : ℤ)^h) :
    (∑ i ∈ u, (orient (c i) (d i) : ℤ) * (orient (e i) (f i) : ℤ)) =
      (-1 : ℤ)^h * ∑ i ∈ u, (orient (a i) (b i) : ℤ) := by
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← haf i hi, mul_comm (orient (a i) (f i) : ℤ),
      reverse_sign (a i) (b i)]
  have bridge := congrArg (fun z : ℤˣ => (z : ℤ)) (combine (b i) (a i) (f i))
  simp only [Units.val_mul] at bridge
  rw [bridge]
  have H : orient (b i) (f i) = orient (c i) (d i) * orient (e i) (f i) := by
    rw [← combine (b i) (c i) (f i), hbc i hi, one_mul,
      ← combine (c i) (d i) (f i), ← combine (d i) (e i) (f i), hde i hi, one_mul]
  rw [H, Units.val_mul]

theorem coefficient_split {A B G : Type} [AddCommGroup G] [DecidableEq G]
    (u : Finset A) (v : Finset B) (a : A → G) (b : B → G)
    (f : A → ℤ) (g : B → ℤ) (q : G) :
    (∑ i ∈ u, ∑ j ∈ v, if a i + b j = q then f i * g j else 0) =
    ∑ t ∈ u.image a, (∑ i ∈ u with a i = t, f i) * (∑ j ∈ v with b j = q - t, g j) := by
  calc
    _ = ∑ t ∈ u.image a, ∑ i ∈ u with a i = t,
          ∑ j ∈ v, if a i + b j = q then f i * g j else 0 := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro i hi
      exact Finset.mem_image_of_mem a hi
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro t _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have h : b j = q - t ↔ a i + b j = q := by
        rw [(Finset.mem_filter.mp hi).2, eq_sub_iff_add_eq, add_comm (b j) t]
      simp only [h, mul_ite, mul_zero]

theorem gap_identity {α : Type} [Fintype α] (τ : Equiv.Perm α) (P σ : α → ℤ)
    (hs : ∀ i, σ i ^ 2 = 1) :
    2 * ((∑ i, P i ^ 2) - ∑ i, σ i * P i * P (τ i)) =
    ∑ i, (P i - σ i * P (τ i)) ^ 2 := by
  have H : (∑ i, P (τ i) ^ 2) = ∑ i, P i ^ 2 :=
    Equiv.sum_comp τ (fun i => P i ^ 2)
  have step (i : α) : (P i - σ i * P (τ i)) ^ 2 =
      P i ^ 2 + P (τ i) ^ 2 - 2 * (σ i * P i * P (τ i)) := by
    rw [sub_sq, mul_pow (σ i), hs, one_mul]
    ring
  simp only [step, sum_sub_distrib, sum_add_distrib, ← mul_sum, H]
  ring

theorem negative_term (p q : ℤ)
    (hp : 24 * p = (-1 : ℤ) ^ inversions types.flatten * (-107075520))
    (hq : 24 * q = (-1 : ℤ) ^ inversions dual.flatten * 148016160) :
    (-1 : ℤ) ^ laplace types * p * q = -27515464063200 ∧
    (-1 : ℤ) ^ laplace types * p * q < 0 ∧ p^2 = 19904803790400 ∧ p^2 ≠ q^2 := by
  obtain ⟨_, _, ht, hd, he, _⟩ := check_types
  rw [ht] at hp
  rw [hd] at hq
  rw [he]
  norm_num at hp hq
  have h₁ : p = -4461480 := by omega
  have h₂ : q = 6167340 := by omega
  rw [h₁, h₂]
  decide +kernel

end Complementary
