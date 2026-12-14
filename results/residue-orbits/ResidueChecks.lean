import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace ResidueOrbits

set_option maxHeartbeats 1600000 in
theorem shifted_terms (P : ℤ) (hP : 3 ≤ P)
    (hpell : ∀ d y : ℤ, (P + 2) * d^2 - (P - 2) * y^4 = 4 → y^2 ≤ P + 1)
    (hsq : ∀ a b y : ℤ, a^2 + b^2 - (P^2 - 2) * a * b = 1 → a = y^2 → a ≤ 1)
    (u : ℕ → ℤ) (hu : u 0 = 0) (hv : u 1 = 1)
    (hr : ∀ j, u (j + 2) = P * u (j + 1) - u j)
    (n : ℕ) (hn : 4 ≤ n) (x : ℤ) :
    u n + 1 ≠ x^2 ∧ u n - 1 ≠ x^2 := by
  have split (a b y : ℤ) (ha : 0 ≤ a) (cp : IsCoprime a b) (h : a*b = y^2) :
      ∃ z : ℤ, a = z^2 := by
    have hh := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_pow] at hh
    have hg : gcd a.natAbs b.natAbs = 1 :=
      (Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (hg.symm ▸ isUnit_one) hh
    refine ⟨d, ?_⟩
    have hh' := congrArg (fun t : ℕ => (t : ℤ)) hd
    simpa only [Nat.cast_pow, Int.natAbs_of_nonneg ha] using hh'
  have gap (a y : ℤ) (l : (a-1)^2 < y^2) (g : y^2 < a^2) (ha : 0 < a) : False := by
    rw [← Int.natAbs_sq y] at l g
    rcases le_or_gt a (y.natAbs : ℤ) with hl | hl
    · nlinarith
    · have : (y.natAbs : ℤ) ≤ a-1 := by omega
      nlinarith [(show (0 : ℤ) ≤ y.natAbs by omega)]
  have sumCase (a b t : ℤ) (h : a^2 + b^2 - P*a*b = 1)
      (hdiv : P ∣ a*b) (large : P+1 < a+b) (ht : t = P*a-(a+b) ∨ t = (a+b)-P*a) :
      (a+b)*t ≠ x^2 := by
    intro bad
    have cp : IsCoprime (a+b) (a*b) :=
      ⟨a+b, -(P+2), by linear_combination h⟩
    have cp' := (cp.of_isCoprime_of_dvd_right hdiv).mul_right
      (cp.of_isCoprime_of_dvd_right (dvd_mul_right a b))
    have cop : IsCoprime (a+b) t := by
      have h1 : IsCoprime (a+b) (P*a-(a+b)) := by
        rw [sub_eq_add_neg, ← neg_one_mul]
        exact cp'.add_mul_right_right (-1)
      rcases ht with e | e
      · rwa [e]
      · rw [e, ← neg_sub]
        exact h1.neg_right
    obtain ⟨y, hy⟩ := split _ _ _ (by omega) cop bad
    have hy' := hpell (a-b) y (by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, ← hy]
      linear_combination 4 * h)
    omega
  have divCase (a b t : ℤ) (h : (P*a)^2 + b^2 - P*(P*a)*b = 1)
      (large : P < P*a) (ht : t = 2*a-b ∨ t = b-2*a) :
      (P*a)*(P*t) ≠ x^2 := by
    intro bad
    have ha : 1 < a := by nlinarith
    have cp : IsCoprime a b := ⟨P^2*a-P^2*b, b, by linear_combination h⟩
    have cop : IsCoprime a t := by
      rcases ht with ht | ht
      · rw [ht, show 2*a-b = -b+2*a by ring]
        exact cp.neg_right.add_mul_right_right 2
      · rw [ht, show b-2*a = b+(-2)*a by ring]
        exact cp.add_mul_right_right (-2)
    have hdx : P ∣ x := by
      apply (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
      exact ⟨a*t, by rw [← bad]; ring⟩
    obtain ⟨z,hz⟩ := hdx
    have eq : a*t = z^2 := by
      apply mul_left_cancel₀ (show P^2 ≠ 0 by positivity)
      rw [hz] at bad
      linear_combination bad
    obtain ⟨y, hy⟩ := split _ _ _ (by omega) cop eq
    have := hsq a (b-a) y (by linear_combination h) hy
    omega
  have traceCase (a b t v : ℤ) (h : a^2 + (P*b)^2 - P*a*(P*b) = 1)
      (ht : t = 2*a-P*(P*b) ∨ t = P*(P*b)-2*a) (tr : t = v^2-2) (hv' : 3 ≤ v) :
      a*t ≠ x^2 := by
    intro bad
    have cp : IsCoprime a (P*(P*b)) :=
      ⟨a, b-a, by linear_combination h⟩
    have cop : IsCoprime a t := by
      rcases ht with ht | ht
      · rw [ht, show 2*a-P*(P*b) = -(P*(P*b))+2*a by ring]
        exact cp.neg_right.add_mul_right_right 2
      · rw [ht, show P*(P*b)-2*a = P*(P*b)+(-2)*a by ring]
        exact cp.add_mul_right_right (-2)
    obtain ⟨y, hy⟩ := split t a x (by nlinarith) cop.symm (by rwa [mul_comm])
    exact gap v y (by nlinarith) (by nlinarith) (by omega)
  have h2 : u 2 = P := by simpa [hu, hv] using hr 0
  have h3 : u 3 = P^2 - 1 := by simpa [h2, hv, sq] using hr 1
  have growth (j : ℕ) : 0 ≤ u j ∧ u j < u (j+1) := by
    induction j with
    | zero => simp [hu,hv]
    | succ j ih =>
      rw [hr j]
      constructor <;> nlinarith [ih.1, ih.2]
  have inc : StrictMono u := strictMono_nat_of_lt_succ (fun j => (growth j).2)
  have norm (j : ℕ) : u j ^ 2 + u (j+1) ^ 2 - P * u j * u (j+1) = 1 := by
    induction j with
    | zero => simp [hu, hv]
    | succ j ih => rw [hr]; linear_combination ih
  have dbl (j : ℕ) : u (2*j) = u j * (2*u (j+1)-P*u j) ∧
      u (2*j+1) = u (j+1)^2 - u j^2 := by
    induction j with
    | zero => simp [hu, hv]
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+2 by omega, hr (2*j+1), hr (2*j), ih.1, ih.2, hr j]
      constructor <;> ring
  have evenDiv (j : ℕ) : P ∣ u (2*j) := by
    induction j with
    | zero => simp [hu]
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+2 by omega, hr]
      exact dvd_sub (dvd_mul_right _ _) ih
  have div (j : ℕ) : P ∣ u j * u (j+1) := by
    rcases Nat.even_or_odd j with ⟨a, ha⟩ | ⟨a, ha⟩
    · apply dvd_mul_of_dvd_left
      rw [ha, ← two_mul]
      exact evenDiv a
    · apply dvd_mul_of_dvd_right
      rw [show j+1 = 2*(a+1) by omega]
      exact evenDiv (a+1)
  have trace (j : ℕ) (hj : 1 ≤ j) : ∃ v : ℤ, 3 ≤ v ∧
      2*u (2*j+1) - P*u (2*j) = v^2 - 2 := by
    refine ⟨2*u (j+1)-P*u j, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [hr i]
      have u1 := inc.monotone (show 1 ≤ i+1 by omega)
      have u2 := inc (show i < i+1 by omega)
      nlinarith
    · rw [(dbl j).1, (dbl j).2]
      linear_combination -2 * norm j
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, (dbl k).1]
    have h2k : 2 ≤ k := by omega
    have hk1 := inc (show 1 < k by omega)
    have hk2 := inc (show 2 < k+1 by omega)
    constructor
    · rw [show u k * (2*u (k+1)-P*u k)+1 =
          (u k+u (k+1))*((u k+u (k+1))-P*u k) by
          linear_combination -1 * norm k]
      exact sumCase _ _ _ (norm k) (div k) (by omega) (Or.inr rfl)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [hr j, show u (j+1)*(2*(P*u (j+1)-u j)-P*u (j+1))-1 =
          (u (j+1)+u j)*(P*u (j+1)-(u (j+1)+u j)) by linear_combination norm j]
      by_cases hj : j = 1
      · subst j
        rw [h2, hv]
        intro bad
        have cop : IsCoprime (P+1) (P*P-(P+1)) :=
          ⟨2-P, 1, by ring⟩
        obtain ⟨z, hz⟩ := split _ _ x (by nlinarith) cop.symm (by rwa [mul_comm])
        exact gap P z (by nlinarith) (by nlinarith) (by omega)
      · have hl := inc (show 1 < j by omega)
        have hm := inc (show 2 < j+1 by omega)
        exact sumCase _ _ _ (by linear_combination norm j) (by rw [mul_comm]; exact div j)
          (by omega) (Or.inl rfl)
  · rw [hk, (dbl k).2]
    have h2k : 2 ≤ k := by omega
    have hkp := inc (show 2 < k + 1 by omega)
    have hp : P < u (k+1) := by omega
    rw [show u (k+1)^2-u k^2+1 = u (k+1)*(2*u (k+1)-P*u k) by
      linear_combination -1 * norm k,
      show u (k+1)^2-u k^2-1 = u k*(P*u (k+1)-2*u k) by
      linear_combination norm k]
    rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · obtain ⟨b,hb⟩ := (show P ∣ u k by rw [hj, ← two_mul]; exact evenDiv j)
      constructor
      · obtain ⟨v,hv',eq⟩ := trace j (by omega)
        rw [show 2*j = k by omega, hb] at eq
        rw [hb]
        exact traceCase _ _ _ v (by rw [← hb]; linear_combination norm k) (Or.inl rfl) eq hv'
      · by_cases he : k = 2
        · rw [he,h2,h3]
          intro bad
          have hdx : P ∣ x := by
            apply (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
            exact ⟨P^2-3, by rw [← bad]; ring⟩
          obtain ⟨z,hz⟩ := hdx
          have eq : P^2-3 = z^2 := by
            apply mul_left_cancel₀ (show P^2 ≠ 0 by positivity)
            rw [hz] at bad
            linear_combination bad
          exact gap P z (by nlinarith) (by nlinarith) (by omega)
        · have hpk := inc (show 2 < k by omega)
          rw [hb, show P*u (k+1)-2*(P*b) = P*(u (k+1)-2*b) by ring]
          exact divCase _ _ _ (by rw [← hb]; exact norm k) (by omega) (Or.inr rfl)
    · obtain ⟨b,hb⟩ := (show P ∣ u (k+1) by
        rw [show k+1 = 2*(j+1) by omega]
        exact evenDiv (j+1))
      constructor
      · rw [hb, show 2*(P*b)-P*u k = P*(2*b-u k) by ring]
        exact divCase _ _ _ (by rw [← hb]; linear_combination norm k) (by omega) (Or.inl rfl)
      · obtain ⟨v,hv',eq⟩ := trace (j+1) (by omega)
        rw [show 2*(j+1) = k+1 by omega, hr k] at eq
        rw [hb]
        exact traceCase _ _ _ v (by rw [← hb]; exact norm k) (Or.inr rfl)
          (by rw [← hb]; linear_combination eq) hv'

set_option maxHeartbeats 900000 in
theorem residue_sets (x a : ℤ) (hx : 3 ≤ x)
    (shifts : ∀ P : ℤ, 3 ≤ P → ∀ u : ℕ → ℤ, u 0 = 0 → u 1 = 1 →
      (∀ j, u (j+2) = P*u (j+1)-u j) → ∀ n : ℕ, 4 ≤ n →
      ∀ y : ℤ, u n+1 ≠ y^2 ∧ u n-1 ≠ y^2) :
    ((1 ≤ a ∧ a < x^2-1 ∧ x^2-1 ∣ a^2-1 ∧ a ∣ (x^2-1)^2-1) ↔
      a = 1 ∨ a = x ∨ a = x^2-2) ∧
    ((1 ≤ a ∧ a < x^2+1 ∧ x^2+1 ∣ a^2-1 ∧ a ∣ (x^2+1)^2-1) ↔
      a = 1 ∨ a = x^2) := by
  have early (n : ℤ) (ha : 1 ≤ a) (han : a < n) (hn : n ∣ a^2-1)
      (hd : a ∣ n^2-1) (hshift : n+1 = x^2 ∨ n-1 = x^2) :
      a = 1 ∨ a = n-1 ∨ a^2 = n+1 := by
    by_cases base : a = 1
    · exact Or.inl base
    by_cases last : a = n-1
    · exact Or.inr (Or.inl last)
    right
    right
    obtain ⟨b,hb⟩ := hn
    obtain ⟨c,hc⟩ := hd
    have cp : IsCoprime a n := ⟨a, -b, by linear_combination hb⟩
    have eq : a*n ∣ a^2+n^2-1 :=
      cp.mul_dvd ⟨a+c, by linear_combination hc⟩ ⟨n+b, by linear_combination hb⟩
    obtain ⟨P,hP⟩ := eq
    have big : 3 ≤ P := by
      have gap : 2 ≤ n-a := by omega
      have hgt : 2*(a*n) < P*(a*n) := by
        nlinarith [mul_self_le_mul_self (by decide : (0 : ℤ) ≤ 2) gap]
      have := Int.lt_of_mul_lt_mul_right hgt (mul_nonneg (by omega) (by omega))
      omega
    let u : ℕ → ℤ := Nat.twoStepInduction 0 1 (fun _ s t => P*t-s)
    have u0 : u 0 = 0 := rfl
    have u1 : u 1 = 1 := rfl
    have ur (j : ℕ) : u (j+2) = P*u (j+1)-u j := rfl
    have u2 : u 2 = P := by simpa [u0,u1] using ur 0
    have descent (r : ℕ) (s t : ℤ) (bound : s ≤ r) (hs : 1 ≤ s) (hst : s < t)
        (norm : s^2+t^2-P*s*t = 1) : ∃ k : ℕ, 1 ≤ k ∧ s = u k ∧ t = u (k+1) := by
      induction r generalizing s t with
      | zero => omega
      | succ r ih =>
        by_cases he : s = 1
        · subst s
          refine ⟨1, by decide, u1.symm, ?_⟩
          rw [u2]
          apply mul_left_cancel₀ (show t ≠ 0 by omega)
          linear_combination norm
        let d := P*s-t
        have prod : d*t = s^2-1 := by
          dsimp [d]
          linear_combination -norm
        have hd0 : 0 < d := by
          apply Int.lt_of_mul_lt_mul_right (a := t) _ (by omega)
          nlinarith [show 2 ≤ s by omega]
        have hds : d < s := by
          apply Int.lt_of_mul_lt_mul_right (a := t) _ (by omega)
          nlinarith
        have nd : d^2+s^2-P*d*s = 1 := by
          dsimp [d]
          linear_combination norm
        obtain ⟨k,hk,hkd,hks⟩ := ih d s (by omega) hd0 hds nd
        refine ⟨k+1, by omega, hks, ?_⟩
        rw [ur k, ← hks, ← hkd]
        dsimp [d]
        ring
    obtain ⟨k,hk,ea,en⟩ := descent a.toNat a n (by omega) ha han
      (by linear_combination hP)
    by_cases hg : 4 ≤ k+1
    · obtain ⟨hp,hm⟩ := shifts P big u u0 u1 ur (k+1) hg x
      rw [en] at hshift
      exact False.elim (hshift.elim hp hm)
    have ek : k = 2 := by
      have hne : k ≠ 1 := fun he => base (by rw [ea, he, u1])
      omega
    rw [ek] at ea en
    rw [ea, en, ur 1, u2, u1]
    ring
  have one (n : ℤ) (hn : 2 ≤ n) :
      (1 : ℤ) ≤ 1 ∧ 1 < n ∧ n ∣ (1 : ℤ)^2-1 ∧ (1 : ℤ) ∣ n^2-1 := by
    simp [show 1 < n by omega]
  have last (n : ℤ) (hn : 2 ≤ n) :
      1 ≤ n-1 ∧ n-1 < n ∧ n ∣ (n-1)^2-1 ∧ n-1 ∣ n^2-1 :=
    ⟨by omega, by omega, ⟨n-2, by ring⟩, ⟨n+1, by ring⟩⟩
  constructor
  · constructor
    · rintro ⟨ha,han,hn,hd⟩
      rcases early (x^2-1) ha han hn hd (Or.inl (by ring)) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (by omega))
      · right
        left
        nlinarith
    · rintro (rfl | rfl | rfl)
      · exact one _ (by nlinarith)
      · exact ⟨by omega, by nlinarith, dvd_refl _, ⟨a^3-2*a, by ring⟩⟩
      · rw [show x^2-2 = x^2-1-1 by ring]
        exact last _ (by nlinarith)
  · constructor
    · rintro ⟨ha,han,hn,hd⟩
      rcases early (x^2+1) ha han hn hd (Or.inr (by ring)) with h | h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
      · rcases le_or_gt a x with hl | hl
        · nlinarith
        · have : x+1 ≤ a := by omega
          nlinarith
    · rintro (rfl | rfl)
      · exact one _ (by nlinarith)
      · have h := last (x^2+1) (by nlinarith)
        rw [add_sub_cancel_right] at h
        exact h

theorem exact_residues (x a : ℤ) (hx : 3 ≤ x)
    (hpell : ∀ P : ℤ, 3 ≤ P → ∀ d y : ℤ, (P + 2) * d^2 - (P - 2) * y^4 = 4 → y^2 ≤ P + 1)
    (hsq : ∀ P : ℤ, 3 ≤ P → ∀ b c y : ℤ,
      b^2 + c^2 - (P^2 - 2) * b * c = 1 → b = y^2 → b ≤ 1) :
    ((1 ≤ a ∧ a < x^2-1 ∧ x^2-1 ∣ a^2-1 ∧ a ∣ (x^2-1)^2-1) ↔
      a = 1 ∨ a = x ∨ a = x^2-2) ∧
    ((1 ≤ a ∧ a < x^2+1 ∧ x^2+1 ∣ a^2-1 ∧ a ∣ (x^2+1)^2-1) ↔
      a = 1 ∨ a = x^2) := by
  exact residue_sets x a hx fun P hP => shifted_terms P hP (hpell P hP) (hsq P hP)

end ResidueOrbits
