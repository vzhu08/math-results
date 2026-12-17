import AstraLive.Model

noncomputable section
open Propelinear
namespace BinaryCube

structure Rule (I : Type) where
  p : Vec I → I → I
  inj : ∀ x i j, p x i = p x j → i = j
  compose : ∀ x y i, p (mix x (p x) y) i = p y (p x i)

structure Link (I : Type) where
  L : Rule I
  R : Rule I
  sep : ∀ x, (∀ i, L.p x i = R.p x i) → ∀ j, x j = false
  a : I
  fixed : ∀ x, R.p x a = a
  unused : ∀ x y : Vec I, (∀ i, i ≠ a → x i = y i) → ∀ j, R.p x j = R.p y j

end BinaryCube
