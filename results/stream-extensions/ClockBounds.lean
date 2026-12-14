import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! Integer lifts of output clocks on a fixed finite fiber.
The initial values can be arbitrary representatives of the output phases.
After that, add actual output lengths, without reducing modulo N. -/

namespace StreamLag

private theorem across {r : ℕ} (u : Fin r → ℤ) (N K : ℤ) (hk : 0 ≤ K)
    (cut : ∀ U : Finset (Fin r), U.Nonempty → U ≠ Finset.univ →
      ∃ x ∈ U, ∃ y ∉ U, ∃ c : ℤ, u x - u y ≡ c [ZMOD N] ∧ |c| ≤ K)
    (x y : Fin r) :
    ∃ c : ℤ, u x - u y ≡ c [ZMOD N] ∧ |c| ≤ (r : ℤ) * K := by
  let P (l : ℕ) := ∃ U : Finset (Fin r), U.Nonempty ∧ l ≤ U.card ∧
    ∀ z ∈ U, ∃ c : ℤ, u x - u z ≡ c [ZMOD N] ∧ |c| ≤ (l : ℤ) * K
  have grow : ∀ l, l ≤ r → P l := by
    intro l hl
    induction l with
    | zero =>
        refine ⟨{x}, ⟨x, by simp⟩, Nat.zero_le _, ?_⟩
        intro z hz
        obtain rfl := Finset.mem_singleton.mp hz
        exact ⟨0, by simp, by simp⟩
    | succ l ih =>
        obtain ⟨U, hU, hc, hu⟩ := ih (by omega)
        have he (z) (hz : z ∈ U) :
            ∃ c : ℤ, u x - u z ≡ c [ZMOD N] ∧ |c| ≤ ((l.succ : ℕ) : ℤ) * K := by
          obtain ⟨c, h, h'⟩ := hu z hz
          exact ⟨c, h, h'.trans (Int.mul_le_mul_of_nonneg_right (by omega) hk)⟩
        by_cases hf : U = Finset.univ
        · exact ⟨U, hU, by simpa [hf] using hl, he⟩
        obtain ⟨v, hv, w, hw, c, h, h'⟩ := cut U hU hf
        refine ⟨insert w U, ⟨w, by simp⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hw]
          omega
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · obtain ⟨d, hd, hd'⟩ := hu v hv
          refine ⟨d + c, ?_, ?_⟩
          · convert hd.add h using 1
            omega
          · rw [Nat.cast_succ, Int.add_mul, Int.one_mul]
            exact (abs_add_le _ _).trans (add_le_add hd' h')
        · exact he z hz
  obtain ⟨U, _, hs, h⟩ := grow r le_rfl
  have hu : U = Finset.univ := Finset.eq_univ_of_card _ <|
    le_antisymm (Finset.card_le_univ _) (by simpa using hs)
  exact h y (by simp [hu])

theorem bounded_lag {r : ℕ} (a : ℕ → Fin r → ℤ) (N W E J : ℤ)
    (hk : 0 ≤ W + E) (hN : 2 * ((r : ℤ) * (W + E)) + J < N)
    (step : ∀ n x y, |(a (n+1) x - a (n+1) y) - (a n x - a n y)| ≤ J)
    (link : ∀ n (U : Finset (Fin r)), U.Nonempty → U ≠ Finset.univ →
      ∃ x ∈ U, ∃ y ∉ U, ∃ t ≥ n, ∃ c : ℤ,
        a t x - a t y ≡ c [ZMOD N] ∧ |c| ≤ W ∧
        |(a t x - a t y) - (a n x - a n y)| ≤ E) :
    ∀ n m x y, |(a n x - a n y) - (a m x - a m y)| ≤ 2 * ((r : ℤ) * (W + E)) := by
  have reps (n) (x y : Fin r) :
      ∃ c : ℤ, a n x - a n y ≡ c [ZMOD N] ∧ |c| ≤ (r : ℤ) * (W + E) := by
    apply across (a n) N (W + E) hk _ x y
    intro U hU hne
    obtain ⟨v, hv, w, hw, t, _, c, h, hc, ht⟩ := link n U hU hne
    let d := (a t v - a t w) - (a n v - a n w)
    refine ⟨v, hv, w, hw, c - d, ?_, (abs_sub _ _).trans (add_le_add hc ht)⟩
    have hh := h.sub (Int.ModEq.refl (n := N) d)
    convert hh using 1
    dsimp [d]
    omega
  intro n m x y
  choose c hc hb using fun i => reps i x y
  have exactStep (i : ℕ) :
      (a (i+1) x - a (i+1) y) - (a i x - a i y) = c (i+1) - c i := by
    have dv := Int.modEq_iff_dvd.mp ((hc (i+1)).sub (hc i))
    have h0 := abs_le.mp (hb i)
    have h1 := abs_le.mp (hb (i+1))
    have h2 := abs_le.mp (step i x y)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)
    omega
  have stable (i : ℕ) : (a i x - a i y) - c i = (a 0 x - a 0 y) - c 0 := by
    induction i with
    | zero => rfl
    | succ i ih => have := exactStep i; omega
  have hn := stable n
  have hm := stable m
  have hc₁ := abs_le.mp (hb n)
  have hc₂ := abs_le.mp (hb m)
  exact abs_le.mpr (by omega)

end StreamLag

/-! An integer walk with few residues and uniformly small steps. -/

namespace ResidueWalk

private theorem upper {s : ℕ} (N D : ℤ) (hD : 0 ≤ D) (hN : (s : ℤ) * D < N)
    (e : ℕ → ℤ) (color : ℕ → Fin s) (h0 : e 0 = 0)
    (step : ∀ j, e (j+1) - e j ≤ D)
    (same : ∀ i j, color i = color j → e i ≡ e j [ZMOD N]) (j : ℕ) :
    e j ≤ (s : ℤ) * D := by
  classical
  by_contra! he
  have hit (i : Fin (s+1)) :
      ∃ t, 0 ≤ e t ∧ e t ≤ (i.val : ℤ) * D ∧
        (i.val ≠ 0 → ((i.val : ℤ) - 1) * D < e t) := by
    by_cases hi : i.val = 0
    · exact ⟨0, by omega, by simp [hi,h0], by simp [hi]⟩
    let b := ((i.val : ℤ) - 1) * D
    have hb : 0 ≤ b := Int.mul_nonneg (by omega) hD
    have hl : b ≤ (s : ℤ) * D := Int.mul_le_mul_of_nonneg_right (by omega) hD
    have ha : ∃ t, b < e t := ⟨j, hl.trans_lt he⟩
    have hs := Nat.find_spec ha
    have hp : 0 < Nat.find ha := by
      by_contra! h
      rw [show Nat.find ha = 0 by omega, h0] at hs
      omega
    have ht := Nat.find_min ha (show Nat.find ha - 1 < Nat.find ha by omega)
    have hd := step (Nat.find ha - 1)
    rw [Nat.sub_add_cancel hp] at hd
    refine ⟨Nat.find ha, by omega, ?_, fun _ => hs⟩
    have hb₁ : b = (i.val : ℤ) * D - D := by
      unfold b
      rw [Int.sub_mul, Int.one_mul]
    omega
  choose t ht using hit
  have apart (i k : Fin (s+1)) (hik : i < k) :
      color (t i) ≠ color (t k) := by
    have hh : i.val < k.val := hik
    have hi := ht i
    have hk := ht k
    have hm := Int.mul_le_mul_of_nonneg_right
      (show (i.val : ℤ) ≤ (k.val : ℤ) - 1 by omega) hD
    have hlt := hk.2.2 (by omega)
    have hub := Int.mul_le_mul_of_nonneg_right
      (show (k.val : ℤ) ≤ (s : ℤ) by omega) hD
    intro heq
    have dv := Int.modEq_iff_dvd.mp (same (t i) (t k) heq)
    have := Int.le_of_dvd (by omega) dv
    omega
  have hinj : Function.Injective (fun i => color (t i)) := by
    intro i k heq
    rcases lt_trichotomy i k with h | h | h
    · exact (apart i k h heq).elim
    · exact h
    · exact (apart k i h heq.symm).elim
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

theorem confined {s : ℕ} (N D : ℤ) (hD : 0 ≤ D) (hN : (s : ℤ) * D < N)
    (e : ℕ → ℤ) (color : ℕ → Fin s) (h0 : e 0 = 0)
    (step : ∀ j, |e (j+1) - e j| ≤ D)
    (same : ∀ i j, color i = color j → e i ≡ e j [ZMOD N]) :
    ∀ j, |e j| ≤ (s : ℤ) * D := by
  intro j
  have hu := upper N D hD hN e color h0 (fun i => (abs_le.mp (step i)).2) same j
  have hl := upper N D hD hN (fun i => -e i) color (by simp [h0])
    (fun i => by have := (abs_le.mp (step i)).1; omega)
    (fun i k h => (same i k h).neg) j
  exact abs_le.mpr (by omega)

end ResidueWalk
