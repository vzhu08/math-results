import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Lucas certificates for the primes used to split denominators. No prime oracle.
The digit count and the exponent on the product are untrusted performance hints. -/

namespace Unitary

structure Prime where
  val : ℕ
  isPrime : val.Prime

namespace Prime

/-- Read one base-32 digit at a time. Even a too-small digit count is sound. -/
def power (p g : ℕ) : ℕ → ℕ → ℕ
  | 0, e => g ^ e % p
  | k+1, e => (power p g k (e / 32) ^ 32 * g ^ (e % 32)) % p

theorem power_eq (p g k e : ℕ) : power p g k e = g ^ e % p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    have he : g ^ e = (g ^ (e / 32)) ^ 32 * g ^ (e % 32) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod' e 32]
    rw [power, ih, he]
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

def factors (qs : List Prime) := (qs.map Prime.val).prod

theorem in_factors {q : ℕ} (hq : q.Prime) (qs : List Prime) (hd : q ∣ factors qs) :
    ∃ r ∈ qs, r.val = q := by
  induction qs with
  | nil =>
    have h : q ∣ 1 := hd
    exact (hq.ne_one (Nat.eq_one_of_dvd_one h)).elim
  | cons p qs ih =>
    change q ∣ p.val * factors qs at hd
    rcases hq.dvd_mul.mp hd with hp | hr
    · exact ⟨p, by simp, ((Nat.prime_dvd_prime_iff_eq hq p.isPrime).mp hp).symm⟩
    obtain ⟨r, hr, he⟩ := ih hr
    exact ⟨r, List.mem_cons_of_mem p hr, he⟩

def check (p g k e : ℕ) (qs : List Prime) : Bool :=
  (2:ℕ).ble p && ((factors qs)^e % (p-1)).beq 0 &&
  (power p g k (p-1)).beq 1 &&
  qs.all (fun q => !(power p g k ((p-1)/q.val)).beq 1)

theorem sound (p g k e : ℕ) (qs : List Prime) (h : check p g k e qs = true) : p.Prime := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
    Bool.not_eq_true', power_eq] at h
  obtain ⟨⟨⟨hp, hdiv⟩, hit⟩, miss⟩ := h
  apply lucas_primality p (g : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hit, Nat.cast_one]
  · intro q hq hd heq
    have hx := hq.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero hdiv))
    obtain ⟨r, hr, rfl⟩ := in_factors hq qs hx
    have hz := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at hz
    have hh := miss r hr
    rw [hz] at hh
    contradiction

def certify (p g k e : ℕ) (qs : List Prime) (h : check p g k e qs = true) : Prime :=
  ⟨p, sound p g k e qs h⟩

def two : Prime := ⟨2, Nat.prime_two⟩

end Prime
end Unitary
