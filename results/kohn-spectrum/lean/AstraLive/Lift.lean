import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic

namespace Kohn

theorem lift_unit {p L D : ℕ} (hp : p.Prime) (hc : p.Coprime L)
    (hd : D ∣ L) (e x : ℕ) (hx : x.Coprime D) :
    ∃ i u : ℕ, u.Coprime (p * D) ∧ Nat.ModEq (p^e * L) (p^i*u) x := by
  have hL : 0 < L := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hp.ne_one (by simpa using hc)
  let y := x + p^e * L
  have hy : y ≠ 0 := (Nat.add_pos_right x (Nat.mul_pos (pow_pos hp.pos e) hL)).ne'
  have hm : Nat.ModEq D y x := Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hd _)
  have hD : y.Coprime D := hm.gcd_eq.trans hx
  refine ⟨y.factorization p, y / p ^ y.factorization p,
    (Nat.coprime_ordCompl hp hy).symm.mul_right
      (Nat.Coprime.of_dvd_left (Nat.ordCompl_dvd y p) hD), ?_⟩
  rw [Nat.ordProj_mul_ordCompl_eq_self]
  exact Nat.add_modEq_right

theorem remove_prime {k : ℕ} (hk : 1 < k) :
    ∃ p L h : ℕ, p.Prime ∧ p.Coprime L ∧ 0 < h ∧ 0 < L ∧ L < k ∧ k = p^h * L := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hk.ne'
  have hk0 := (Nat.zero_lt_one.trans hk).ne'
  have hh := hp.factorization_pos_of_dvd hk0 hd
  have hL := Nat.ordCompl_pos p hk0
  refine ⟨p, k / p ^ k.factorization p, k.factorization p, hp,
    Nat.coprime_ordCompl hp hk0, hh, hL, ?_, (Nat.ordProj_mul_ordCompl_eq_self k p).symm⟩
  simpa only [one_mul, Nat.ordProj_mul_ordCompl_eq_self] using
    Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow hh.ne' hp.one_lt) hL

end Kohn
