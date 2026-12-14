import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace HigherFKG

set_option maxHeartbeats 700000 in
theorem shared_switch {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (D : R → R) (leibniz : ∀ x y, D (x * y) = D x * y + x * D y)
    (φ H A B C V W p q : R)
    (hφ : D φ = φ * (1 - H)) (hH : D H = W - H) (hC : D C = V - C)
    (h₀ : 0 ≤ φ * (V - A * B)) (h₁ : 0 ≤ D (φ * H))
    (h₂ : 0 ≤ D (φ * C)) (h₃ : 0 ≤ φ * H)
    (h₄ : 0 ≤ H - A - B + C) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ φ * ((p + q) * (q * V + p * W) - (q * A + p * H) * (q * B + p * H)) := by
  have identity :
      φ * ((p + q) * (q * V + p * W) - (q * A + p * H) * (q * B + p * H)) =
      q * q * (φ * (V - A * B)) + p * (p + q) * D (φ * H) +
        p * q * (D (φ * C) + φ * H * (H - A - B + C)) := by
    rw [leibniz φ H, leibniz φ C, hφ, hH, hC]
    ring
  rw [identity]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hq hq) h₀)
    (mul_nonneg (mul_nonneg hp (add_nonneg hp hq)) h₁))
    (mul_nonneg (mul_nonneg hp hq) (add_nonneg h₂ (mul_nonneg h₃ h₄)))

end HigherFKG

namespace KahnBound

set_option maxHeartbeats 900000 in
theorem curvature (x y X Y h l δ R E M I J H : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ X) (hY : y ≤ Y)
    (hh : 0 ≤ h) (hl : 0 ≤ l) (hd : 0 ≤ δ) (hr : 0 ≤ R) (he : 0 ≤ E)
    (hc : R ^ 2 ≤ δ * E)
    (hm : M ≤ l + I * y + δ * X + R) (hn : M ≤ h + J * x)
    (ha : (I + J) * y ≤ 2 * (h + l + R))
    (hb : (I + J) * x ≤ 2 * (h + l + R + δ * X))
    (hH : 2 * (x * l + y * h) + (E + δ * (X ^ 2 + Y ^ 2)) / 12 ≤ H) :
    6 * (h * y + M * (x + y)) ≤ 288 * H := by
  have X0 : 0 ≤ X := hx.trans hX
  have Y0 : 0 ≤ Y := hy.trans hY
  have mixed : (I + J) * x * y ≤
      2 * (x * l + y * h) + R * (x + y) + 2 * δ * X * Y := by
    rcases le_total x y with hp | hp
    · linarith only [mul_le_mul_of_nonneg_right ha hx,
        mul_nonneg hd (mul_nonneg X0 Y0), mul_le_mul_of_nonneg_left hp hr,
        mul_le_mul_of_nonneg_left hp hh]
    · linarith only [mul_le_mul_of_nonneg_right hb hy,
        mul_le_mul_of_nonneg_left hY (mul_nonneg hd X0),
        mul_le_mul_of_nonneg_left hp hr, mul_le_mul_of_nonneg_left hp hl]
  have est : ∀ a : ℝ, 2 * R * a ≤ E + δ * a ^ 2 := by
    intro a
    rcases hd.eq_or_lt with ez | hp
    · have rz : R = 0 := by nlinarith [show δ = 0 by exact ez.symm]
      rw [rz, ← ez]
      linarith only [he]
    · apply le_of_mul_le_mul_left _ hp
      linarith only [sq_nonneg (R - δ * a), hc]
  have main : h * y + M * (x + y) ≤
      4 * (x * l + y * h) + 4 * (E + δ * (X ^ 2 + Y ^ 2)) := by
    linarith only [mul_le_mul_of_nonneg_right hm hx,
      mul_le_mul_of_nonneg_right hn hy, mixed, est X, est Y,
      mul_le_mul_of_nonneg_left hX hr, mul_le_mul_of_nonneg_left hY hr,
      mul_le_mul_of_nonneg_left hX (mul_nonneg hd X0),
      mul_nonneg hd (sq_nonneg (X - Y)), he, mul_nonneg hx hl,
      mul_nonneg hd (sq_nonneg X), mul_nonneg hd (sq_nonneg Y)]
  linarith only [main, hH, mul_nonneg hx hl, mul_nonneg hy hh]

end KahnBound

namespace CubeCertificate

set_option maxHeartbeats 1500000 in
theorem covariance {R : Type*} [CommRing R] (x0 x1 x2 x3 x4 x5 x6 x7 : R) :
    6 * (100 * (15*x0^2 + 11*(x1^2 + x2^2 + x4^2) +
      13*(x3^2 + x5^2 + x6^2 + x7^2)) -
      (15*x0 + 11*(x1+x2+x4) + 13*(x3+x5+x6+x7))^2) =
      312 * (
        (x7 - x3)^2 +
        (x7 - x3)^2 +
        (x7 - x6)^2 +
        (x7 - x5)^2 +
        (x7 - x6)^2 +
        (x7 - x5)^2) +
      75 * (
        (x1 - x0 + x2 - x0)^2 +
        (x2 - x0 + x1 - x0)^2 +
        (x4 - x0 + x2 - x0)^2 +
        (x1 - x0 + x4 - x0)^2 +
        (x2 - x0 + x4 - x0)^2 +
        (x4 - x0 + x1 - x0)^2) +
      69 * (
        (x1 - x0 + x3 - x1)^2 +
        (x2 - x0 + x3 - x2)^2 +
        (x4 - x0 + x6 - x4)^2 +
        (x1 - x0 + x5 - x1)^2 +
        (x2 - x0 + x6 - x2)^2 +
        (x4 - x0 + x5 - x4)^2) +
      711 * (
        (x1 - x0 + x3 - x2)^2 +
        (x2 - x0 + x3 - x1)^2 +
        (x4 - x0 + x6 - x2)^2 +
        (x1 - x0 + x5 - x4)^2 +
        (x2 - x0 + x6 - x4)^2 +
        (x4 - x0 + x5 - x1)^2) +
      195 * (
        (x1 - x0 + x7 - x6)^2 +
        (x2 - x0 + x7 - x5)^2 +
        (x4 - x0 + x7 - x3)^2 +
        (x1 - x0 + x7 - x6)^2 +
        (x2 - x0 + x7 - x5)^2 +
        (x4 - x0 + x7 - x3)^2) +
      156 * (
        (x3 - x1 + x3 - x2)^2 +
        (x3 - x2 + x3 - x1)^2 +
        (x6 - x4 + x6 - x2)^2 +
        (x5 - x1 + x5 - x4)^2 +
        (x6 - x2 + x6 - x4)^2 +
        (x5 - x4 + x5 - x1)^2) +
      117 * (
        (x3 - x1 + x6 - x4)^2 +
        (x3 - x2 + x5 - x4)^2 +
        (x6 - x4 + x3 - x1)^2 +
        (x5 - x1 + x6 - x2)^2 +
        (x6 - x2 + x5 - x1)^2 +
        (x5 - x4 + x3 - x2)^2) +
      624 * (
        (x3 - x1 + x7 - x5)^2 +
        (x3 - x2 + x7 - x6)^2 +
        (x6 - x4 + x7 - x5)^2 +
        (x5 - x1 + x7 - x3)^2 +
        (x6 - x2 + x7 - x3)^2 +
        (x5 - x4 + x7 - x6)^2) := by
  ring

end CubeCertificate
