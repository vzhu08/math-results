/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Integer windows are half-open and translated by an arbitrary integer. -/
namespace GapDensity

open Filter

noncomputable section

open scoped Classical

/-- Members of A in the L consecutive integers beginning at a. -/
def window (A : Set ℤ) (a : ℤ) (L : ℕ) : Finset ℤ :=
  (Finset.Ico a (a + (L : ℤ))).filter (· ∈ A)

/-- Largest proportion in a translate of an interval of length L. -/
def concentration (A : Set ℤ) (L : ℕ) : ℝ :=
  ⨆ a : ℤ, ((window A a L).card : ℝ) / L

/-- Upper Banach density on the integers. -/
def upperBanachDensity (A : Set ℤ) : ℝ :=
  limsup (concentration A) atTop

/-- Phases in the closed radius-R neighbourhood of the integers. -/
def band (α R : ℝ) : Set ℤ :=
  {d | ∃ j : ℤ, |(d : ℝ) * α - (j : ℝ)| ≤ R}

/-- Any enlargement of the radius contains the phases, up to finitely many values. -/
def inBand (A : Set ℤ) (α R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset ℤ, ∀ d ∈ A, d ∉ F → d ∈ band α (R + ε)

end

end GapDensity

/- The step and first-arrival definitions are from FormalConjectures/OEIS/153330.lean
at d824babbad769d5dfaf05b19bed6958b6649987b. No conjecture is imported. -/
namespace OeisA153330

/-- Single step of the Collatz mapping. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

open Classical in
/-- Number of iterations required to turn $n$ into 1 in the Collatz process,
or `none` if $n$ does not terminate. -/
noncomputable def collatzSteps (n : ℕ) : Option ℕ :=
  if n = 0 then none
  else if ∃ k : ℕ, (collatzStep^[k]) n = 1 then
    some (sInf {k : ℕ | (collatzStep^[k]) n = 1})
  else
    none

/-- The odd departure count up to time h, with no steps taken at time h. -/
def oddBefore (n h : ℕ) : ℕ :=
  ((Finset.range h).filter fun i => (collatzStep^[i]) n % 2 = 1).card

/-- Rho for a trajectory of h ordinary steps from n to one. -/
noncomputable def heightResidue (n h : ℕ) : ℝ :=
  (2 : ℝ)^h / ((n : ℝ) * (6 : ℝ)^(oddBefore n h))

/-- The sole outside input concerns positive starts reaching one. -/
def ResidueBound : Prop :=
  ∀ n h : ℕ, 0 < n → collatzSteps n = some h →
    1 ≤ heightResidue n h ∧ heightResidue n h < (1331964 : ℝ) / 1000000

/-- Distinct absolute differences in first arrival times at fixed spacing s. -/
def heightGaps (s : ℕ) : Set ℤ :=
  {d | ∃ n h t : ℕ, 0 < n ∧ collatzSteps n = some h ∧
    collatzSteps (n + s) = some t ∧ d = |(t : ℤ) - (h : ℤ)|}

end OeisA153330

namespace GapDensity

/-!
A uniform count for irrational rotations.

On a block [a, a + q), approximate α by a reduced p/q. For each hit d choose
an integer j near dα. The integer (d - a)p - qj distinguishes the hits.
Its displacement from -qaα is at most qR + 1, independently of a.
-/

open Filter
open scoped Classical

noncomputable section

/-- Bounding the denominator of the good approximants also bounds the numerator. -/
private theorem largeApproximation {α : ℝ} (hα : Irrational α) (B : ℝ) :
    ∃ r : ℚ, B < (r.den : ℝ) ∧ |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 := by
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  obtain ⟨N, hN⟩ := exists_nat_gt (max B ((|α| + 1) * B))
  have hfin := (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).prod
    (Set.finite_Icc (0 : ℕ) N)
  let f : ℤ × ℕ → ℚ := fun p => (p.1 : ℚ) / (p.2 : ℚ)
  by_contra h
  refine hinf ((hfin.image f).subset ?_)
  intro r hr
  change |α - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 at hr
  have hd : (r.den : ℝ) ≤ B :=
    le_of_not_gt (fun hgt => h ⟨r, hgt, hr⟩)
  have hd1 : (1 : ℝ) ≤ (r.den : ℝ) := by
    exact_mod_cast (show 1 ≤ r.den from r.pos)
  have hd0 : 0 < (r.den : ℝ) := lt_of_lt_of_le zero_lt_one hd1
  have herr : |α - (r : ℝ)| < 1 := by
    refine hr.trans_le ?_
    rw [div_le_iff₀ (pow_pos hd0 2), one_mul]
    nlinarith [sq_nonneg ((r.den : ℝ) - 1)]
  have hrat : |(r : ℝ)| ≤ |α| + 1 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp herr
    exact abs_le.mpr ⟨by linarith [neg_le_abs α], by linarith [le_abs_self α]⟩
  have hnum : |(r.num : ℝ)| ≤ (|α| + 1) * B := by
    rw [Rat.cast_def, abs_div, abs_of_pos hd0] at hrat
    exact ((div_le_iff₀ hd0).mp hrat).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  have hm : |(r.num : ℝ)| ≤ (N : ℝ) :=
    hnum.trans ((le_max_right _ _).trans hN.le)
  have hdN : (r.den : ℝ) ≤ (N : ℝ) :=
    hd.trans ((le_max_left _ _).trans hN.le)
  refine ⟨(r.num, r.den), ?_, ?_⟩
  · change (-(N : ℤ) ≤ r.num ∧ r.num ≤ (N : ℤ)) ∧ (0 ≤ r.den ∧ r.den ≤ N)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hm
    exact ⟨⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩,
      ⟨Nat.zero_le _, by exact_mod_cast hdN⟩⟩
  · exact Rat.num_div_den r
private theorem mem_window {A : Set ℤ} {a d : ℤ} {L : ℕ} :
    d ∈ window A a L ↔ (a ≤ d ∧ d < a + (L : ℤ)) ∧ d ∈ A := by
  simp only [window, Finset.mem_filter, Finset.mem_Ico]

private theorem window_le (A : Set ℤ) (a : ℤ) (L : ℕ) : (window A a L).card ≤ L := by
  unfold window
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Int.card_Ico]

/-- The closed real interval contains at most one more integer than its length. -/
private theorem integer_count (lo hi : ℝ) (hle : lo ≤ hi) :
    ((Finset.Icc ⌈lo⌉ ⌊hi⌋).card : ℝ) ≤ hi - lo + 1 := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊hi⌋ + 1 - ⌈lo⌉
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
    push_cast
    linarith [Int.floor_le hi, Int.le_ceil lo]
  · rw [show (⌊hi⌋ + 1 - ⌈lo⌉).toNat = 0 by omega]
    push_cast
    linarith

/-- Points of a q-block have different codes, even with arbitrary integer lifts. -/
private theorem code_injective (r : ℚ) (a : ℤ) (j : ℤ → ℤ) {x y : ℤ}
    (hx : a ≤ x ∧ x < a + (r.den : ℤ)) (hy : a ≤ y ∧ y < a + (r.den : ℤ))
    (he : (x-a)*r.num - (r.den : ℤ)*j x = (y-a)*r.num - (r.den : ℤ)*j y) :
    x = y := by
  have hd : (r.den : ℤ) ∣ (x - y) * r.num := by
    refine ⟨j x - j y, ?_⟩
    linarith only [he]
  have h : (r.den : ℤ) ∣ x - y :=
    r.isCoprime_num_den.symm.dvd_of_dvd_mul_right hd
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have hn : (r.den : ℤ) ∣ y - x := by simpa only [neg_sub] using dvd_neg.mpr h
    have := Int.le_of_dvd (sub_pos.mpr hxy) hn
    omega
  · exact hxy
  · have := Int.le_of_dvd (sub_pos.mpr hxy) h
    omega

/-- Only the local position in the block multiplies the approximation error. -/
private theorem code_close {α R : ℝ} (r : ℚ)
    (hr : |α - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {a d j : ℤ} (hd : a ≤ d ∧ d < a + (r.den : ℤ))
    (hj : |(d : ℝ)*α - (j : ℝ)| ≤ R) :
    |(((d-a)*r.num - (r.den : ℤ)*j : ℤ) : ℝ) + (r.den : ℝ)*a*α| ≤
      (r.den : ℝ)*R + 1 := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have he : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by
    rw [Rat.cast_def]
    field_simp
  have hδ : |(d : ℝ) - a| < (r.den : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr hd.1))]
    exact_mod_cast (show d - a < (r.den : ℤ) by omega)
  have hsmall : |((d : ℝ) - a) * ((r.den : ℝ) * ((r : ℝ) - α))| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_pos hp, abs_sub_comm (r : ℝ)]
    calc
      _ ≤ (r.den : ℝ) * ((r.den : ℝ) * (1 / (r.den : ℝ)^2)) :=
        mul_le_mul hδ.le (mul_le_mul_of_nonneg_left hr.le hp.le) (by positivity) hp.le
      _ = 1 := by field_simp
  have hmain : |(r.den : ℝ)*((d : ℝ)*α-j)| ≤ (r.den : ℝ) * R := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hj hp.le
  push_cast
  rw [← he, show ((d : ℝ) - a) * ((r.den : ℝ) * (r : ℝ)) - r.den * (j : ℝ) +
      r.den * (a : ℝ) * α =
      (r.den : ℝ) * ((d : ℝ)*α-j) + ((d : ℝ) - a) * ((r.den : ℝ) * ((r : ℝ)-α)) by ring]
  exact (abs_add_le _ _).trans (add_le_add hmain hsmall)

/-- The q-block estimate uses a constant error independent of the starting integer. -/
theorem block_bound {α R : ℝ} (hR : 0 ≤ R) (r : ℚ)
    (hr : |α - (r : ℝ)| < 1 / (r.den : ℝ)^2) (a : ℤ) :
    ((window (band α R) a r.den).card : ℝ) ≤ 2 * R * r.den + 3 := by
  let S := window (band α R) a r.den
  have hj : ∀ d : ℤ, ∃ j : ℤ, d ∈ S → |(d : ℝ)*α - (j : ℝ)| ≤ R := by
    intro d
    by_cases hd : d ∈ S
    · obtain ⟨j, hj⟩ := (mem_window.mp hd).2
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  obtain ⟨j, hj'⟩ := Classical.axiomOfChoice hj
  let f : ℤ → ℤ := fun d => (d-a)*r.num - (r.den : ℤ)*j d
  let c := (r.den : ℝ) * (a : ℝ) * α
  let t := (r.den : ℝ) * R + 1
  have ht : 0 ≤ t := by unfold t; positivity
  let T : Finset ℤ := Finset.Icc ⌈-t-c⌉ ⌊t-c⌋
  have hm : Set.MapsTo f S T := by
    intro d hd
    have h : |(f d : ℝ) + c| ≤ t :=
      code_close r hr (mem_window.mp hd).1 (hj' d hd)
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    exact code_injective r a j (mem_window.mp hx).1 (mem_window.mp hy).1 he
  calc
    _ ≤ (T.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card_of_injOn f hm hi)
    _ ≤ t - c - (-t - c) + 1 := integer_count _ _ (by linarith)
    _ = _ := by unfold t; ring

private theorem split_window (A : Set ℤ) (a : ℤ) (q L : ℕ) (hq : q ≤ L) :
    (window A a L).card ≤ (window A a q).card + (window A (a + q) (L - q)).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro d hd
  obtain ⟨⟨ha, hb⟩, hd⟩ := mem_window.mp hd
  rw [Finset.mem_union, mem_window, mem_window]
  rcases lt_or_ge d (a + q) with hl | hl
  · exact Or.inl ⟨⟨ha, hl⟩, hd⟩
  · exact Or.inr ⟨⟨hl, by omega⟩, hd⟩

/-- Cover every translate by q-blocks and a leftover of length less than q. -/
private theorem long_window (A : Set ℤ) {q : ℕ} (hq : 0 < q)
    {c : ℝ} (hc : 0 ≤ c)
    (block : ∀ a : ℤ, ((window A a q).card : ℝ) ≤ c*q)
    (L : ℕ) (a : ℤ) : ((window A a L).card : ℝ) ≤ c*L + q := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    rcases lt_or_ge L q with hl | hl
    · have hle : ((window A a L).card : ℝ) ≤ q :=
        Nat.cast_le.mpr ((window_le A a L).trans hl.le)
      exact hle.trans (le_add_of_nonneg_left (by positivity))
    have hsub := ih (L-q) (by omega) (a + q)
    rw [Nat.cast_sub hl] at hsub
    calc
      _ ≤ ((window A a q).card : ℝ) + (window A (a + q) (L-q)).card := by
        exact_mod_cast split_window A a q L hl
      _ ≤ c*q + (c*((L : ℝ)-q)+q) := add_le_add (block a) hsub
      _ = _ := by ring

private theorem concentration_nonneg (A : Set ℤ) (L : ℕ) :
    0 ≤ concentration A L := by
  unfold concentration
  have hb : BddAbove (Set.range fun a : ℤ => ((window A a L).card : ℝ) / L) := by
    refine ⟨(L : ℝ) / L, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (window_le A a L)) (by positivity)
  exact (show (0 : ℝ) ≤ ((window A 0 L).card : ℝ) / L by positivity).trans
    (le_ciSup hb (0 : ℤ))

private theorem transfer (A S : Set ℤ) (F : Finset ℤ)
    (cover : ∀ d ∈ A, d ∉ F → d ∈ S) (a : ℤ) (L : ℕ) :
    (window A a L).card ≤ (window S a L).card + F.card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro d hd
  obtain ⟨hi, hm⟩ := mem_window.mp hd
  rw [Finset.mem_union, mem_window]
  by_cases h : d ∈ F
  · exact Or.inr h
  · exact Or.inl ⟨hi, cover d hm h⟩

/-- A uniform affine bound survives the supremum and upper limit. -/
private theorem density_le_slope (A : Set ℤ) (c K : ℝ)
    (h : ∀ (L : ℕ) (a : ℤ), ((window A a L).card : ℝ) ≤ c*L + K) :
    upperBanachDensity A ≤ c := by
  by_contra! hgt
  obtain ⟨b, hcb, hbd⟩ := exists_between hgt
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (b-c))
  have hle : upperBanachDensity A ≤ b := by
    unfold upperBanachDensity
    refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (concentration_nonneg A)) ?_
    filter_upwards [eventually_ge_atTop (N+1)] with L hL
    have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk : K < (L : ℝ)*(b-c) :=
      (div_lt_iff₀ (sub_pos.mpr hcb)).mp (hN.trans_le (Nat.cast_le.mpr (by omega)))
    unfold concentration
    refine ciSup_le fun a => (div_le_iff₀ hpos).mpr ?_
    linarith only [h L a, hk]
  exact hbd.not_ge hle

/-- Every set confined to the band up to arbitrarily small enlargements has
upper Banach density bounded by twice the radius. No Collatz assumption enters. -/
theorem density_of_band {A : Set ℤ} {α R : ℝ}
    (hα : Irrational α) (hR : 0 ≤ R) (hA : inBand A α R) :
    upperBanachDensity A ≤ 2 * R := by
  by_contra! hgt
  let ε := (upperBanachDensity A - 2*R) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by norm_num)
  obtain ⟨F, hf⟩ := hA ε hε
  obtain ⟨r, hq, hr⟩ := largeApproximation hα (3 / ε)
  have h3 : 3 < (r.den : ℝ)*ε := (div_lt_iff₀ hε).mp hq
  let c := 2*R + 3*ε
  have hb (a : ℤ) : ((window (band α (R+ε)) a r.den).card : ℝ) ≤ c*r.den := by
    unfold c
    linarith only [block_bound (show 0 ≤ R+ε by positivity) r hr a, h3]
  have hle : upperBanachDensity A ≤ c := by
    apply density_le_slope A c ((r.den : ℝ) + F.card)
    intro L a
    calc
      _ ≤ ((window (band α (R+ε)) a L).card : ℝ) + F.card := by
        exact_mod_cast transfer A (band α (R+ε)) F hf a L
      _ ≤ c*L + r.den + F.card :=
        add_le_add (long_window _ r.pos (by unfold c; positivity) hb L a) le_rfl
      _ = _ := by ring
  unfold c ε at hle
  linarith

end

end GapDensity

namespace OeisA153330

open GapDensity

/-! Application to terminating trajectories of the ordinary Collatz map. -/

private theorem log6pos : 0 < Real.log 6 := Real.log_pos (by norm_num)

/-- Rationality would give a positive power of six equal to a power of two. -/
theorem irrationalSlope : Irrational (Real.log 2 / Real.log 6) := by
  unfold Irrational
  rintro ⟨r, hr⟩
  have hp : (0 : ℝ) < r := by
    rw [hr]
    exact div_pos (Real.log_pos (by norm_num)) log6pos
  have hnum : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hp)
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hlog : Real.log ((2 : ℝ) ^ r.den) = Real.log ((6 : ℝ) ^ r.num.toNat) := by
    have hcast : (r.num.toNat : ℝ) = r.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
    rw [Real.log_pow, Real.log_pow, hcast]
    rw [Rat.cast_def] at hr
    have hcross := (div_eq_div_iff hd.ne' log6pos.ne').mp hr
    linarith only [hcross]
  have he : (2 : ℕ) ^ r.den = (6 : ℕ) ^ r.num.toNat := by
    have he := Real.log_injOn_pos
      (show (2 : ℝ) ^ r.den ∈ Set.Ioi 0 from
        pow_pos (show (0 : ℝ) < 2 by norm_num) r.den)
      (show (6 : ℝ) ^ r.num.toNat ∈ Set.Ioi 0 from
        pow_pos (show (0 : ℝ) < 6 by norm_num) r.num.toNat) hlog
    exact_mod_cast he
  have hdvd : 3 ∣ (2 : ℕ) ^ r.den := by
    rw [he]
    exact dvd_trans (show 3 ∣ (6 : ℕ) by norm_num) (dvd_pow_self _ (by omega))
  have := (show Nat.Prime 3 by decide).dvd_of_dvd_pow hdvd
  norm_num at this

private theorem cap_gt_one : (1 : ℝ) < 1331964 / 1000000 := by norm_num

/-- The strict numerical inequality uses only integer powers and monotonicity. -/
theorem numericalCut :
    2 * (Real.log ((1331964 : ℝ) / 1000000) / Real.log 6) < (32 : ℝ) / 100 := by
  have h := Real.log_lt_log (by positivity)
    (show ((1331964 : ℝ) / 1000000)^25 < (6 : ℝ)^4 by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  rw [← mul_div_assoc, div_lt_iff₀ log6pos]
  push_cast at h
  linarith only [h]

private theorem log_bounds (bound : ResidueBound) (n h : ℕ) (hn : 0 < n)
    (hh : collatzSteps n = some h) :
    0 ≤ (h : ℝ)*Real.log 2 - (Real.log n + (oddBefore n h : ℝ)*Real.log 6) ∧
      (h : ℝ)*Real.log 2 - (Real.log n + (oddBefore n h : ℝ)*Real.log 6)
        ≤ Real.log ((1331964 : ℝ)/1000000) := by
  obtain ⟨hl, hu⟩ := bound n h hn hh
  have he : 0 ≤ Real.log (heightResidue n h) ∧
      Real.log (heightResidue n h) ≤ Real.log ((1331964 : ℝ)/1000000) :=
    ⟨Real.log_nonneg hl, Real.log_le_log (lt_of_lt_of_le zero_lt_one hl) hu.le⟩
  rw [heightResidue, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at he
  exact he

private theorem log_translation (n s : ℕ) (hn : 0 < n) :
    Real.log n ≤ Real.log (n+s : ℕ) ∧
      Real.log (n+s : ℕ) - Real.log n ≤ (s : ℝ) / n := by
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm : 0 < ((n+s : ℕ) : ℝ) := by positivity
  refine ⟨Real.log_le_log hnp (Nat.cast_le.mpr (Nat.le_add_right n s)), ?_⟩
  rw [← Real.log_div hm.ne' hnp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hm hnp)).trans ?_
  rw [Nat.cast_add, add_div, div_self hnp.ne']
  linarith

private theorem abs_band {α R : ℝ} {d j : ℤ}
    (h : |(d : ℝ)*α - (j : ℝ)| ≤ R) : |d| ∈ band α R := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]
    exact ⟨j, h⟩
  · rw [abs_of_nonpos hd]
    refine ⟨-j, ?_⟩
    rw [Int.cast_neg, Int.cast_neg, show -(d : ℝ) * α - -(j : ℝ) =
      -((d : ℝ) * α - (j : ℝ)) by ring, abs_neg]
    exact h

/-- At fixed spacing the log of the ratio of the two positive starts tends to zero.
Only a finite set of gap values needs to be discarded for each enlarged band. -/
theorem fixedSpacingBand (bound : ResidueBound) (s : ℕ) :
    inBand (heightGaps s) (Real.log 2 / Real.log 6)
      (Real.log ((1331964 : ℝ) / 1000000) / Real.log 6) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / (ε * Real.log 6))
  let D (m : ℕ) : ℤ := |(((collatzSteps (m+s)).getD 0 : ℕ) : ℤ) -
    (((collatzSteps m).getD 0 : ℕ) : ℤ)|
  refine ⟨(Finset.range N).image D, ?_⟩
  rintro d ⟨n, h, t, hn, hh, ht, rfl⟩ hd
  have hlarge : N ≤ n := by
    by_contra! hl
    apply hd
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hl, by simp [D, hh, ht]⟩
  have hs : (s : ℝ) / n ≤ ε * Real.log 6 := by
    have h := (div_lt_iff₀ (mul_pos hε log6pos)).mp (hN.trans_le (Nat.cast_le.mpr hlarge))
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
    linarith only [h]
  obtain ⟨h1, h2⟩ := log_bounds bound n h hn hh
  obtain ⟨h3, h4⟩ := log_bounds bound (n+s) t (by omega) ht
  obtain ⟨h5, h6⟩ := log_translation n s hn
  apply abs_band (j := (oddBefore (n+s) t : ℤ) - (oddBefore n h : ℤ))
  simp only [Int.cast_sub, Int.cast_natCast]
  rw [← mul_div_assoc,
    div_sub' log6pos.ne', abs_div, abs_of_pos log6pos, div_le_iff₀ log6pos]
  rw [add_mul (Real.log _ / Real.log 6) ε, div_mul_cancel₀ _ log6pos.ne']
  apply abs_le.mpr
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,hs]

/-- For each positive spacing, distinct absolute first-arrival gaps occupy
at most the stated proportion in the upper Banach density sense.
The residue inequality is supplied explicitly. Both starts must reach one. -/
theorem fixedSpacingDensity (bound : ResidueBound) (s : ℕ) (_hs : 0 < s) :
    GapDensity.upperBanachDensity (heightGaps s) ≤
      2 * (Real.log ((1331964 : ℝ) / 1000000) / Real.log 6) ∧
    2 * (Real.log ((1331964 : ℝ) / 1000000) / Real.log 6) < (32 : ℝ) / 100 := by
  refine ⟨density_of_band irrationalSlope ?_ (fixedSpacingBand bound s), numericalCut⟩
  exact div_nonneg (Real.log_nonneg cap_gt_one.le) log6pos.le

end OeisA153330

#print axioms OeisA153330.fixedSpacingDensity
#print axioms GapDensity.block_bound
#print axioms GapDensity.density_of_band
#print axioms OeisA153330.irrationalSlope
#print axioms OeisA153330.numericalCut
#print axioms OeisA153330.fixedSpacingBand
