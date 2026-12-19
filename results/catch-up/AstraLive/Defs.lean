import Mathlib.Data.Finset.Card

namespace CatchUpStep

abbrev Sign := Finset ℕ → ℕ → Prop

structure Rules (L W : Sign) : Prop where
  exclusive : ∀ S k, L S k → W S k → False
  losing : ∀ S k, L S k → ∀ x ∈ S,
    if x < k then L (S.erase x) (k - x) else W (S.erase x) (x - k)
  winning : ∀ S k, W S k → ∃ x ∈ S,
    if x < k then W (S.erase x) (k - x) else L (S.erase x) (x - k)

end CatchUpStep
