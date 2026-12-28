import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section

namespace AsymmetricFourier

abbrev Test := SchwartzMap ℝ ℂ
def rad (x : ℝ) := 1 + |x|
theorem rad_one (x : ℝ) : 1 ≤ rad x := le_add_of_nonneg_right (abs_nonneg _)
theorem rad_pos (x : ℝ) : 0 < rad x := zero_lt_one.trans_le (rad_one _)

structure Window (L Ω : Set ℝ) (a δ τ K : ℝ) where
  T : ℝ
  w : ℝ
  E : Finset ℝ
  B : Finset ℝ
  tpos : 0 < T
  tmax : T ≤ K * rad a
  wpos : 0 < w
  wmax : w ≤ 1
  wmin : w⁻¹ ≤ K * (rad a) ^ τ
  center : a ∈ E
  near : ∀ x ∈ L, |x| ≤ 2 * rad a → x ∈ E
  spacing : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → δ ≤ T * |x - y|
  size : (B.card : ℝ) ≤ K * (rad a)^2
  band : ∀ y ∈ B, |y| ≤ T/2 + 1
  outside : ∀ x ∈ Ω, x ∉ B → T/2 + 1 ≤ |x|
  apart : ∀ x ∈ Ω, ∀ y ∈ B, x ≠ y → w ≤ |x - y|

structure Plan (L M : Set ℝ) where
  Ω : Set ℝ
  original : M ⊆ Ω
  z : ℕ → ℝ
  extra : ∀ i, z i ∈ Ω
  distinct : Function.Injective z
  fresh : ∀ i, z i ∉ M
  isolated : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Ω, x ≠ z i → r ≤ |x - z i|
  countable : L.Countable
  finite : ∀ R : ℝ, {x | x ∈ L ∧ rad x ≤ R}.Finite
  decay : Summable (fun x : L => ((rad x : ℝ)^4)⁻¹)
  δ : ℝ
  τ : ℝ
  K : ℝ
  delta : 1 < δ
  small : 0 < τ ∧ τ < 1
  constant : 1 ≤ K
  base : ℝ
  windows : ∀ a ∈ L, base ≤ rad a → Nonempty (Window L Ω a δ τ K)

structure Packets (L Ω : Set ℝ) (τ : ℝ) where
  f : ℝ → Test
  zero : ∀ a ∈ L, ∀ y ∈ Ω, 𝓕 (f a) y = 0
  growth : ∀ p k : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ a ∈ L,
    SchwartzMap.seminorm ℂ p k (f a) ≤ C * (rad a)^q
  defect : ∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ a ∈ L, ∀ x ∈ L,
    (rad x)^p * ‖(if x = a then (1 : ℂ) else 0) - f a x‖ ≤
      C * rad a ^ 2 * (rad a ^ τ)^p

end AsymmetricFourier
