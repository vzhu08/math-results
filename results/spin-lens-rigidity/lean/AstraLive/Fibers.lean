import AstraLive.LensBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp

namespace SpectralGeometry.Spin

private lemma angle_cos_eq {q i j : ℤ} (hq : 0 < q) :
    Real.cos (angle q i) = Real.cos (angle q j) ↔
      2*q ∣ i-j ∨ 2*q ∣ i+j := by
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hinj (a b : ℤ) : angle q a = angle q b ↔ a = b := by
    rw [angle, angle, div_left_inj₀ hqr, mul_right_inj' Real.pi_ne_zero, Int.cast_inj]
  have hplus (n : ℤ) :
      2 * n * Real.pi + angle q j = angle q (2*q*n+j) := by
    unfold angle
    push_cast
    field_simp
  have hminus (n : ℤ) :
      2 * n * Real.pi - angle q j = angle q (2*q*n-j) := by
    unfold angle
    push_cast
    field_simp
  rw [eq_comm, Real.cos_eq_cos_iff]
  simp_rw [hplus, hminus, hinj]
  constructor
  · rintro ⟨n,h|h⟩
    · exact Or.inl ⟨n,by omega⟩
    exact Or.inr ⟨n,by omega⟩
  rintro (⟨n,h⟩|⟨n,h⟩)
  · exact ⟨n,Or.inl (by omega)⟩
  exact ⟨n,Or.inr (by omega)⟩

theorem pole_eq {q i j : ℤ} (hq : 0 < q) :
    pole q i = pole q j ↔ q ∣ i-j ∨ q ∣ i+j := by
  rw [pole,pole,angle_cos_eq hq]
  constructor
  · rintro (⟨n,h⟩|⟨n,h⟩)
    · rw [mul_assoc] at h
      exact Or.inl ⟨n,by omega⟩
    rw [mul_assoc] at h
    exact Or.inr ⟨n,by omega⟩
  rintro (⟨n,h⟩|⟨n,h⟩)
  · exact Or.inl ⟨n,by rw [mul_assoc]; omega⟩
  exact Or.inr ⟨n,by rw [mul_assoc]; omega⟩

private lemma pole_mul {q i j : ℤ} (hq : 0 < q) (h : pole q i = pole q j) (p : ℤ) :
    pole q (p*i) = pole q (p*j) := by
  rw [pole_eq hq] at h ⊢
  rw [← mul_sub, ← mul_add]
  exact h.imp (dvd_mul_of_dvd_right · p) (dvd_mul_of_dvd_right · p)

private lemma weight_eq {q p s i j : ℤ} (hq : 0 < q) (hp : Odd p)
    (hs : s = 1 ∨ s = -1) (h : pole q i = pole q j) : weight q p s i = weight q p s j := by
  have he : ∃ t : ℤ, p-s = 2*t := by
    obtain ⟨k,hk⟩ := hp
    rcases hs with rfl|rfl
    · exact ⟨k,by omega⟩
    exact ⟨k+1,by omega⟩
  obtain ⟨t,ht⟩ := he
  simpa only [weight, ht, mul_assoc, pole] using pole_mul hq h t

-- Use the unique natural representative of a label in the prescribed range.
private def rep (q i : ℤ) : ℕ := (i % q).toNat

private lemma rep_mem {q : ℤ} (hq : 0 < q) (i : ℤ) :
    rep q i ∈ Finset.range q.toNat := by
  rw [Finset.mem_range, rep]
  have := Int.emod_lt_of_pos i hq
  omega

private lemma rep_mod {q : ℤ} (hq : 0 < q) (i : ℤ) : (rep q i : ℤ) ≡ i [ZMOD q] := by
  unfold rep
  rw [Int.toNat_of_nonneg (Int.emod_nonneg i hq.ne')]
  exact Int.emod_emod _ _

private lemma pole_mod {q i j : ℤ} (hq : 0 < q) (h : i ≡ j [ZMOD q]) :
    pole q i = pole q j := (pole_eq hq).mpr (Or.inl (Int.modEq_iff_dvd.mp h.symm))

theorem fiber_pos {q : ℤ} (hq : 0 < q) (k : ℤ) : 0 < (fiber q k).card :=
  Finset.card_pos.mpr ⟨rep q k, Finset.mem_filter.mpr ⟨rep_mem hq k, pole_mod hq (rep_mod hq k)⟩⟩

theorem fiber_zero {q : ℤ} (hq : 0 < q) : (fiber q 0).card = 1 := by
  have he : fiber q 0 = {0} := by
    ext j
    rw [fiber, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, pole_eq hq]
    constructor
    · rintro ⟨hj,hd⟩
      have hz : q ∣ (j : ℤ) := by simpa using hd
      rw [Int.dvd_iff_emod_eq_zero, Int.emod_eq_of_lt (by omega) (by omega)] at hz
      omega
    rintro rfl
    exact ⟨by omega,by simp⟩
  rw [he, Finset.card_singleton]

private lemma sum_fiber {q k : ℤ} (g : ℤ → ℝ)
    (he : ∀ j, pole q j = pole q k → g j = g k) :
    (∑ j ∈ Finset.range q.toNat, if pole q j = pole q k then g j else 0) =
      ((fiber q k).card : ℝ) * g k := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _j ∈ fiber q k, g k :=
      Finset.sum_congr rfl fun j hj => he j (Finset.mem_filter.mp hj).2
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem dbl_eq {q p s : ℤ} (hq : 0 < q) (hp : Odd p) (hs : s = 1 ∨ s = -1) (k : ℤ) :
    dbl q p s (pole q k) = ((fiber q k).card : ℝ) *
      (if pole q (p*k) = pole q k then weight q p s k else 0) := by
  simp only [dbl,ite_and]
  apply sum_fiber (q := q) (k := k)
    (fun j => if pole q (p*j) = pole q k then weight q p s j else 0)
  intro j hj
  rw [pole_mul hq hj p, weight_eq hq hp hs hj]

theorem front_eq {q p s : ℤ} (hq : 0 < q) (hp : Odd p) (hs : s = 1 ∨ s = -1) (k : ℤ) :
    front q p s (pole q k) = ((fiber q k).card : ℝ) *
      (weight q p s k / (pole q k - pole q (p*k))) := by
  apply sum_fiber (q := q) (k := k)
    (fun j => weight q p s j / (pole q k - pole q (p*j)))
  intro j hj
  rw [pole_mul hq hj p, weight_eq hq hp hs hj]

private lemma rep_product {q p r : ℤ} (hq : 0 < q) (hr : 2*q ∣ p*r - 1) (j : ℕ) :
    p * (rep q (r*j) : ℤ) ≡ (j : ℤ) [ZMOD q] := by
  have hpr : p*r ≡ 1 [ZMOD q] :=
    (Int.modEq_iff_dvd.mpr (dvd_trans (dvd_mul_left q 2) hr)).symm
  refine ((rep_mod hq (r*j)).mul_left p).trans ?_
  rw [← mul_assoc]
  simpa only [one_mul] using hpr.mul_right (j : ℤ)

private lemma rep_inverse {q p r : ℤ} (hq : 0 < q) (hr : 2*q ∣ p*r - 1)
    (j : ℕ) (hj : j ∈ Finset.range q.toNat) :
    rep q (p * (rep q (r*j) : ℤ)) = j := by
  rw [Finset.mem_range] at hj
  rw [rep, (rep_product hq hr j).eq, Int.emod_eq_of_lt (by omega) (by omega)]
  simp

-- At period 2q, multiplying the angle by r exchanges the two weights
-- either directly or after reflection, according to the sign s.
private lemma weight_swap {q p r s : ℤ} (hq : 0 < q) (hs : s = 1 ∨ s = -1)
    (hr : 2*q ∣ p*r - 1) (j : ℤ) :
    weight q p s (r*j) = weight q r s j := by
  rw [weight,weight,angle_cos_eq hq]
  obtain ⟨n,hn⟩ := hr
  rcases hs with rfl|rfl
  · right
    refine ⟨n*j, ?_⟩
    rw [← mul_assoc (2*q) n j, ← hn]
    ring
  left
  refine ⟨n*j, ?_⟩
  rw [← mul_assoc (2*q) n j, ← hn]
  ring

theorem back_eq {q p r s : ℤ} (hq : 0 < q) (hp : Odd p) (hs : s = 1 ∨ s = -1)
    (hr : 2*q ∣ p*r - 1) (c : ℝ) : back q p s c = front q r s c := by
  have hr' : 2*q ∣ r*p - 1 := by rw [mul_comm r p]; exact hr
  symm
  unfold back front
  refine Finset.sum_nbij' (fun j : ℕ => rep q (r*j)) (fun j : ℕ => rep q (p*j))
    (fun _ _ => rep_mem hq _) (fun _ _ => rep_mem hq _)
    (rep_inverse hq hr) (rep_inverse hq hr') ?_
  intro j _
  have he := pole_mod hq (rep_mod hq (r*j))
  rw [pole_mod hq (rep_product hq hr j), weight_eq hq hp hs he, weight_swap hq hs hr, he]

end SpectralGeometry.Spin
