-- Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

namespace ScoreLists

universe uI uS uL uR

structure TestList (I : Type uI) (S : Type uS) (n : ℕ) where
  s : S
  a : ℝ
  pos : Fin n → I
  t : Fin n → ℝ

variable {I : Type uI} {S : Type uS} {L : Type uL} {R : Type uR}
variable {n : ℕ} [Fintype I]

noncomputable def mean (f : I → ℝ) : ℝ :=
  Finset.univ.sum f / (Fintype.card I : ℝ)

def BadLeft (δ : ℝ) (Y : S → I → ℝ) (q : TestList I S n) : Prop :=
  q.a + δ / 2 ≤ mean (Y q.s) ∧
    ∀ j : Fin n, Y q.s (q.pos j) - δ / 8 < q.t j

def BadRight (δ : ℝ) (X : S → I → ℝ) (q : TestList I S n) : Prop :=
  q.a + δ / 2 ≤ 1 - mean (X q.s) ∧
    ∀ j : Fin n, q.t j ≤ X q.s (q.pos j) + δ / 8

end ScoreLists
