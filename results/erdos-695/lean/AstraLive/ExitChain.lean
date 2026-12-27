import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace Erdos695Run

def primes : List ℕ := [3, 5, 11, 13, 19, 59, 163, 211]

def covers (p : ℕ) : Bool :=
  (List.range p).all fun r => r == 0 ||
    (List.range 210).any fun j => 2^j * r % p == 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cert : primes.all covers = true := by decide +kernel

def State (n w : ℕ) : Prop := ∀ p ∈ primes, p ∣ n + w

private theorem limits {p : ℕ} (h : p ∈ primes) : 1 < p ∧ p ≤ 211 := by
  simp [primes] at h
  omega

private theorem avoid {n p : ℕ} (hp : p ∈ primes)
    (hn : Nat.Prime n ∧ 211 < n) : ¬ p ∣ n := by
  intro h
  have := hn.1.eq_one_or_self_of_dvd p h
  have := limits hp
  omega

theorem initial (q m : ℕ → ℕ)
    (hp : ∀ i ≤ 215, Nat.Prime (q i) ∧ 211 < q i)
    (hs : ∀ i < 215, q (i + 1) = m i * q i + 1)
    (ht : ∀ i < 209, m i = 2) : State (q 209) 1 := by
  have run (j : ℕ) (hj : j ≤ 209) : q j + 1 = 2^j * (q 0 + 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hs j (by omega), ht j (by omega), pow_succ, mul_right_comm, ← ih (by omega)]
      ring
  intro p h
  have h1 := (limits h).1
  rw [run 209 le_rfl]
  apply dvd_mul_of_dvd_right
  let r := (q 0 + 1) % p
  have hc : covers p = true := List.all_eq_true.mp cert p h
  have hr := List.all_eq_true.mp hc r
    (List.mem_range.mpr (Nat.mod_lt _ (by omega : 0 < p)))
  simp only [Bool.or_eq_true, beq_iff_eq] at hr
  rcases hr with hr | hr
  · exact Nat.dvd_of_mod_eq_zero hr
  · obtain ⟨j, hj, he⟩ := List.any_eq_true.mp hr
    have hj' := List.mem_range.mp hj
    have he' : 2^j * r % p = 1 := eq_of_beq he
    have hm : 2^j * r ≡ 1 [MOD p] := he'.trans (Nat.mod_eq_of_lt h1).symm
    have hn : q j + 1 ≡ 0 + 1 [MOD p] := by
      rw [run j (by omega)]
      exact ((Nat.mod_modEq (q 0 + 1) p).symm.mul_left _).trans hm
    exact (avoid h (hp j (by omega)) (Nat.modEq_zero_iff_dvd.mp
      (Nat.ModEq.add_right_cancel' 1 hn))).elim

def successors (w : ℕ) : List ℕ :=
  [2, 4, 6, 8, 10].filter fun a => primes.all fun p => (a*w - 1) % p != 0

theorem advance {q m : ℕ → ℕ}
    (hp : ∀ i ≤ 215, Nat.Prime (q i) ∧ 211 < q i)
    (hs : ∀ i < 215, q (i + 1) = m i * q i + 1)
    (hm : ∀ i, 209 ≤ i → i < 215 → m i < 12)
    (i w : ℕ) (hi : 209 ≤ i) (hi' : i < 215) (hw : 0 < w) (st : State (q i) w) :
    m i ∈ successors w ∧ State (q (i+1)) (m i * w - 1) := by
  have small := hm i hi hi'
  have ha := hp i (by omega)
  have hb := hp (i+1) hi'
  have rel := hs i hi'
  have nz : 0 < m i := by
    by_contra h
    rw [show m i = 0 by omega, zero_mul] at rel
    omega
  have odd : q i % 2 = 1 := ha.1.eq_two_or_odd.resolve_left (by omega)
  have even : m i % 2 = 0 := by
    have h := hb.1.eq_two_or_odd.resolve_left (by omega)
    rw [rel, Nat.add_mod, Nat.mul_mod, odd, mul_one, Nat.mod_mod] at h
    omega
  have ht : State (q (i+1)) (m i * w - 1) := by
    intro p h
    have eq : q (i+1) + (m i * w - 1) = m i * (q i + w) := by
      rw [rel, Nat.mul_add]
      have := Nat.mul_pos nz hw
      omega
    rw [eq]
    exact dvd_mul_of_dvd_right (st p h) _
  refine ⟨List.mem_filter.mpr ⟨?_, List.all_eq_true.mpr ?_⟩, ht⟩
  · simp
    omega
  · intro p h
    apply bne_iff_ne.mpr
    intro hz
    exact avoid h hb ((Nat.dvd_add_iff_left (Nat.dvd_of_mod_eq_zero hz)).mpr (ht p h))

end Erdos695Run
