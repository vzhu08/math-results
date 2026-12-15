import AstraLive.Sieve

namespace SpecialNumbers

def Hit (r : ℝ) : Prop :=
  ∃ k z : ℤ, 0 < k ∧ r * k = (z : ℝ)

def Recurs (u : ℕ → ℤ) : Prop :=
  ∃ E : LinearRecurrence ℂ, 0 < E.order ∧ E.IsSolution (fun n => (u n : ℂ))

private def progression (c : ℤ) (n : ℕ) : ℤ := c * ((n : ℤ) + 2)

private lemma progression_recurs (c : ℤ) : Recurs (progression c) := by
  refine ⟨⟨2, fun i => if i.val = 0 then -1 else 2⟩, by decide, ?_⟩
  intro n
  dsimp only
  rw [Fin.sum_univ_two]
  simp [progression]
  ring

theorem hit_special {r : ℝ} (h : Hit r) : Special r := by
  obtain ⟨k, z, hk, he⟩ := h
  refine ⟨progression k, fun n => mul_pos hk (by omega), ?_, ?_⟩
  · intro i j hij
    exact mul_lt_mul_of_pos_left (by omega) hk
  · have hw : (fun n => ⌊r * progression k n⌋) = progression z := by
      funext n
      unfold progression
      rw [Int.cast_mul, ← mul_assoc, he, ← Int.cast_mul, Int.floor_intCast]
    change Recurs (fun n => ⌊r * progression k n⌋)
    rw [hw]
    exact progression_recurs _

private lemma sign_prod (r : ℝ) : r * (sign r : ℝ) = |r| := by
  by_cases h : 0 < r
  · simp [sign, h, abs_of_pos h]
  · simp [sign, h, abs_of_nonpos (le_of_not_gt h)]

private lemma abs_prod (r : ℝ) : |r| * (sign r : ℝ) = r := by
  by_cases h : 0 < r
  · simp [sign, h, abs_of_pos h]
  · simp [sign, h, abs_of_nonpos (le_of_not_gt h)]

/-- Express the candidate index with a floor so both signs share one formula. -/
private noncomputable def idx (r : ℝ) (u : ℤ) :=
  sign r * (-⌊-(1/|r|) * (u : ℝ)⌋)

private lemma index_value {r : ℝ} (hr : r ≠ 0) (u : ℤ) :
    r * idx r u = u + |r| * phase (1/|r|) u := by
  unfold idx phase Int.fract
  rw [Int.cast_mul, Int.cast_neg, ← mul_assoc, sign_prod]
  have h : |r| * (1/|r|) = 1 := mul_div_cancel₀ _ (abs_ne_zero.mpr hr)
  linarith only [congrArg (fun t : ℝ => t * (u : ℝ)) h]

private lemma positive_index {r : ℝ} {u k : ℤ} (big : 2 ≤ sign r * u)
    (lo : (u : ℝ) ≤ r * k) (hi : r * k ≤ (u : ℝ) + 1) : 0 < k := by
  by_contra hn
  have h : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hn
  by_cases hp : 0 < r
  · simp [sign, hp] at big
    have hu : (2 : ℝ) ≤ u := by exact_mod_cast big
    linarith only [hu, lo, mul_nonpos_of_nonneg_of_nonpos hp.le h]
  · simp [sign, hp] at big
    have hu : (2 : ℝ) ≤ -(u : ℝ) := by exact_mod_cast big
    linarith only [hu, hi, mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hp) h]

private lemma increasing_indices {r : ℝ} {u : ℕ → ℤ} (ho : Ordered (sign r) u)
    (hw : ∀ i, ⌊r * idx r (u i)⌋ = u i) :
    StrictMono (fun i => idx r (u i)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_contra hn
  have hc : (idx r (u (n+1)) : ℝ) ≤ idx r (u n) := Int.cast_le.mpr (le_of_not_gt hn)
  have hu := (ho n).2
  by_cases hp : 0 < r
  · simp [sign, hp] at hu
    have h := Int.floor_mono (mul_le_mul_of_nonneg_left hc hp.le)
    rw [hw, hw] at h
    exact (not_lt_of_ge h) hu
  · simp [sign, hp] at hu
    have h := Int.floor_mono (mul_le_mul_of_nonpos_left hc (le_of_not_gt hp))
    rw [hw, hw] at h
    omega

/-- A possible equality at the upper endpoint forces a nonzero
    integral multiple of the slope to be integral. -/
private lemma special_of_closed {r : ℝ} {u : ℕ → ℤ} (hr : r ≠ 0)
    (ho : Ordered (sign r) u) (hc : Recurs u)
    (he : ∀ i, |r| * phase (1/|r|) (u i) ≤ 1) : Special r := by
  by_cases hit : Hit r
  · exact hit_special hit
  have hb (i : ℕ) : (u i : ℝ) ≤ r * idx r (u i) ∧ r * idx r (u i) ≤ (u i : ℝ) + 1 := by
    rw [index_value hr]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (Int.fract_nonneg _)),
      add_le_add_right (he i) _⟩
  have hp (i : ℕ) := positive_index (ho i).1 (hb i).1 (hb i).2
  have hw (i : ℕ) : ⌊r * idx r (u i)⌋ = u i := by
    apply Int.floor_eq_iff.mpr
    refine ⟨(hb i).1, lt_of_le_of_ne (hb i).2 ?_⟩
    intro heq
    exact hit ⟨_, u i + 1, hp i, by rw [Int.cast_add, Int.cast_one, heq]⟩
  refine ⟨_, hp, increasing_indices ho hw, ?_⟩
  change Recurs (fun i => ⌊r * idx r (u i)⌋)
  simp only [hw]
  exact hc

theorem small_special {r : ℝ} (h : |r| ≤ 1) : Special r := by
  by_cases hr : r = 0
  · exact hit_special ⟨1, 0, by decide, by simp [hr]⟩
  refine special_of_closed hr (u := progression (sign r)) ?_ (progression_recurs _) ?_
  · intro n
    by_cases hp : 0 < r <;> simp [progression, sign, hp]
  · intro i
    exact (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans h

theorem fits_special {r : ℝ} {u : ℕ → ℤ} (hr : 1 < |r|) (hc : Recurs u)
    (hf : Fits (sign r) (1/|r|) u) : Special r := by
  have h := lt_trans zero_lt_one hr
  refine special_of_closed (abs_pos.mp h) hf.1 hc ?_
  intro i
  exact (mul_le_mul_of_nonneg_left (hf.2 i) h.le).trans_eq (mul_div_cancel₀ _ h.ne')

private lemma floor_order {r : ℝ} (hr : 1 < |r|) {k l : ℤ} (hk : 2 ≤ k) (hl : k < l) :
    2 ≤ sign r * ⌊r * k⌋ ∧ sign r * ⌊r * k⌋ < sign r * ⌊r * l⌋ := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l by omega)
  have hd : (1 : ℝ) ≤ (l : ℝ) - k := by linarith
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have p := mul_le_mul_of_nonneg_right hr.le hk0
  have q := mul_le_mul_of_nonneg_right hr.le (zero_le_one.trans hd)
  have h1 := Int.floor_le (r * k)
  have h2 := Int.lt_floor_add_one (r * k)
  have h3 := Int.floor_le (r * l)
  have h4 := Int.lt_floor_add_one (r * l)
  by_cases hp : 0 < r
  · rw [abs_of_pos hp] at p q
    simp only [sign, ite_eq_left hp, one_mul]
    constructor
    · have : (2 : ℝ) - 1 < ⌊r * k⌋ := by linarith
      have : (2 : ℤ) - 1 < ⌊r * k⌋ := by exact_mod_cast this
      omega
    · exact (Int.cast_lt (R := ℝ)).mp (by linarith)
  · rw [abs_of_nonpos (le_of_not_gt hp)] at p q
    simp only [sign, ite_eq_right hp, neg_one_mul, neg_lt_neg_iff]
    constructor
    · have : (2 : ℝ) ≤ -(⌊r * k⌋ : ℝ) := by linarith
      exact_mod_cast this
    · exact (Int.cast_lt (R := ℝ)).mp (by linarith)

private lemma floor_phase {r : ℝ} (hr : 1 < |r|) (k : ℤ) :
    phase (1/|r|) ⌊r * k⌋ ≤ 1/|r| := by
  let x := 1/|r|
  have hp := lt_trans zero_lt_one hr
  have hx : 0 < x := one_div_pos.mpr hp
  have h1 : x < 1 := (div_lt_one hp).mpr hr
  have hxr : x * r = sign r := by
    calc
      x * r = x * (|r| * (sign r : ℝ)) := congrArg (x * ·) (abs_prod r).symm
      _ = sign r := by rw [← mul_assoc, show x * |r| = 1 by exact div_mul_cancel₀ _ hp.ne', one_mul]
  let e := r * k - ⌊r * k⌋
  have he : 0 ≤ e := sub_nonneg.mpr (Int.floor_le _)
  have he' : e < 1 := by unfold e; linarith only [Int.lt_floor_add_one (r * k)]
  have hlt : x * e < x := mul_lt_of_lt_one_right hx he'
  suffices phase x ⌊r * k⌋ = x * e by exact this.le.trans hlt.le
  apply Int.fract_eq_iff.mpr
  refine ⟨mul_nonneg hx.le he, hlt.trans h1, -(sign r * k), ?_⟩
  unfold e
  rw [Int.cast_neg, Int.cast_mul, ← hxr]
  ring

theorem special_fits {r : ℝ} (hr : 1 < |r|) (h : Special r) :
    ∃ u : ℕ → ℤ, Recurs u ∧ Fits (sign r) (1/|r|) u := by
  obtain ⟨N, hp, hm, E, hd, hw⟩ := h
  refine ⟨fun i => ⌊r * N (1+i)⌋, ⟨E, hd, ?_⟩, ?_, fun i => floor_phase hr _⟩
  · intro n
    simpa only [Nat.add_assoc] using hw (1+n)
  · intro i
    have hk : 2 ≤ N (1+i) := by
      have := hm (show 0 < 1+i by omega)
      have := hp 0
      omega
    exact floor_order hr hk (hm (show 1+i < 1+(i+1) by omega))

end SpecialNumbers
