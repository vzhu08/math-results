import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SpectralGeometry.Spin

def divisor (q x : ℤ) : ℤ := Int.gcd q x

def reduced (q x : ℤ) := q / divisor q x

def exceptional (q x : ℤ) := reduced q x = 15 ∨ reduced q x = 30

def shift (q x y : ℤ) := 2 * q ∣ 2 * (y - x) - q

def inversePair (q x y : ℤ) := q ∣ x + y + 2 * x * y

def parity (q x t : ℤ) : ℤ :=
  (if q ∣ x - t then 1 else 0) - (if q ∣ x + t then 1 else 0)

def entry (q n x t : ℤ) : ℤ :=
  parity q x t - (if 4 ∣ n then parity q x (t + q / 2) else 0)

def channel (q x y z w : ℤ) : Prop :=
  divisor q x = divisor q z ∧
    (¬ exceptional q x → ∀ t : ℤ,
      entry q (reduced q x) x t + entry q (reduced q x) y t =
      entry q (reduced q x) z t + entry q (reduced q x) w t)

end SpectralGeometry.Spin
