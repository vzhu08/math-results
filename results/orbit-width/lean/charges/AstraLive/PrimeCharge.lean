import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic

open Finset

/-- The first oversized entry forces the second block to exist and excludes a second
oversized entry there, since the clock values would agree modulo the next power. -/
private lemma charge_block
    (p s L : ℕ) (hp : Nat.Prime p) (hlen : p ^ s ≤ L)
    (h : ℕ → ℕ) (size : ∀ i, i < L → h i ≤ L)
    (powers : ∀ i, i < L → ∃ k : ℕ, h i = p ^ k)
    (a : ℤ) (clock : ∀ i, i < L → (h i : ℤ) ∣ a - (i : ℤ)) :
    ∃ v : ℕ, ∀ t < p ^ s, v + t < L ∧ h (v + t) ∣ p ^ s := by
  have large (i : ℕ) (hi : i < L) (hbad : ¬h i ∣ p ^ s) : p ^ (s+1) ∣ h i := by
    obtain ⟨k, hk⟩ := powers i hi
    rw [hk] at hbad ⊢
    exact pow_dvd_pow p (Nat.lt_of_not_ge (fun hle => hbad (pow_dvd_pow p hle)))
  have hlen' : 2 * p ^ s ≤ p ^ (s + 1) := by
    rw [pow_succ, mul_comm (p ^ s)]
    exact Nat.mul_le_mul_right _ hp.two_le
  by_cases hg : ∀ t < p ^ s, h t ∣ p ^ s
  · exact ⟨0, fun t ht => by simpa using And.intro (ht.trans_le hlen) (hg t ht)⟩
  push Not at hg
  obtain ⟨i, hi, hbad⟩ := hg
  have hi' := hi.trans_le hlen
  have di := large i hi' hbad
  obtain ⟨k, hk⟩ := powers i hi'
  have hpos : 0 < h i := hk.symm ▸ pow_pos hp.pos _
  have htlen := hlen'.trans ((Nat.le_of_dvd hpos di).trans (size i hi'))
  refine ⟨p ^ s, ?_⟩
  intro t ht
  have hj : p ^ s + t < L := by omega
  refine ⟨hj, ?_⟩
  by_contra hbad'
  have dj := large _ hj hbad'
  have ci := dvd_trans (Int.natCast_dvd_natCast.mpr di) (clock i hi')
  have cj := dvd_trans (Int.natCast_dvd_natCast.mpr dj) (clock _ hj)
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub ci cj) (by omega)
  omega

private lemma charge_residues (b v : ℕ) (hb : 0 < b) (a : ℤ) :
    ∃ j : ℕ → ℕ, (range b).image j = range b ∧ Set.InjOn j ↑(range b) ∧
      ∀ t : ℕ, (j t : ℤ) = (a - ↑(v + t)) % (b : ℤ) := by
  let f (t : ℕ) := a - (↑(v + t) : ℤ)
  let j (t : ℕ) := (f t % (b : ℤ)).toNat
  have hb' : 0 < (b : ℤ) := by omega
  have hj (t : ℕ) : (j t : ℤ) = f t % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hb'.ne')
  have hsub : (range b).image j ⊆ range b := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    have hlt := Int.emod_lt_of_pos (f t) hb'
    rw [← hj] at hlt
    exact mem_range.mpr (by omega)
  have hinj : Set.InjOn j ↑(range b) := by
    intro t ht u hu he
    have ht' := mem_range.mp ht
    have hu' := mem_range.mp hu
    have hd (k : ℕ) : (b : ℤ) ∣ f k - (j k : ℤ) := by
      rw [hj, Int.emod_def, sub_sub_cancel]
      exact dvd_mul_right _ _
    have hdiv := dvd_sub (hd t) (hd u)
    rw [he] at hdiv
    unfold f at hdiv
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
    omega
  exact ⟨j, eq_of_subset_of_card_le hsub (card_image_iff.mpr hinj).ge, hinj, hj⟩

theorem OrbitWidth.primeCharge
    (p s L n : ℕ) (hp : Nat.Prime p) (hlen : p ^ s ≤ L)
    (h : ℕ → ℕ) (size : ∀ i, i < L → h i ≤ L)
    (powers : ∀ i, i < L → ∃ k : ℕ, h i = p ^ k)
    (clock : ∃ a : ℤ, ∀ i, i < L → (h i : ℤ) ∣ a - (i : ℤ)) :
    ∑ j ∈ Finset.range (p ^ s), (n : ℝ) / (Nat.gcd j (p ^ s) : ℝ) ≤
      ∑ i ∈ Finset.range L, (n : ℝ) / (h i : ℝ) := by
  obtain ⟨a, ha⟩ := clock
  obtain ⟨v, hv⟩ := charge_block p s L hp hlen h size powers a ha
  have hb : 0 < p ^ s := pow_pos hp.pos _
  obtain ⟨j, himg, hinj, hj⟩ := charge_residues (p ^ s) v hb a
  let cost (k : ℕ) := (n : ℝ) / (Nat.gcd k (p ^ s) : ℝ)
  have hreindex : ∑ k ∈ range (p ^ s), cost k = ∑ t ∈ range (p ^ s), cost (j t) := by
    exact (congrArg (fun S => ∑ k ∈ S, cost k) himg.symm).trans (sum_image hinj)
  let q (i : ℕ) := (n : ℝ) / (h i : ℝ)
  calc
    _ = ∑ t ∈ range (p ^ s), cost (j t) := hreindex
    _ ≤ ∑ t ∈ range (p ^ s), q (v + t) := by
      refine sum_le_sum ?_
      intro t ht
      obtain ⟨hi, hd⟩ := hv t (mem_range.mp ht)
      have hjd : h (v+t) ∣ j t := by
        apply Int.natCast_dvd_natCast.mp
        rw [hj, Int.emod_def]
        exact dvd_sub (ha _ hi) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)
      have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right (j t) hb) (Nat.dvd_gcd hjd hd)
      have hpos : 0 < h (v+t) := by
        obtain ⟨k, hk⟩ := powers _ hi
        rw [hk]
        exact pow_pos hp.pos _
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n)
        (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
    _ = ∑ i ∈ (range (p ^ s)).image (v + ·), q i :=
      (sum_image (fun _ _ _ _ he => Nat.add_left_cancel he)).symm
    _ ≤ ∑ i ∈ range L, q i := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
        exact mem_range.mpr (hv t (mem_range.mp ht)).1
      · exact fun i _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
