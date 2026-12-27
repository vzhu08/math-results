import AstraLive.Alternating
import AstraLive.Eliminate
import AstraLive.ExpandLeft
import AstraLive.Prefix
import AstraLive.Regroup
import AstraLive.Specialize
import AstraLive.Straightening
import AstraLive.Truncate

open MvPolynomial Finset

theorem Amrr.reduction (n : ℕ) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    let N := n * (n - 1) / 2
    let geom := fun z : MvPolynomial (Fin n) ℤ => ∑ k ∈ Finset.range (N + 1), z ^ k
    let ker := (∏ i : Fin n, geom (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * geom (x i * x j)
    let ct := fun a : Fin n → ℕ =>
      (ker * ∏ i : Fin n, (1 + x i) ^ a i).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin n => i.val + a i))
    ct Fin.val =
      ((∏ i : Fin n, (1 + x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
          (x j - x i) * (1 + x j + x i * x j)).coeff
            (Finsupp.equivFunOnFinite.symm (fun i : Fin n => 2 * i.val)) := by
  intro x N geom ker ct
  have h := Amrr.specialize n ker (Amrr.alternating n N)
  have he : (fun i : Fin n => i.val + i.val) = fun i : Fin n => 2 * i.val :=
    funext (fun i => (Nat.two_mul i.val).symm)
  dsimp only [ct]
  rw [he]
  exact h.trans ((congrArg (fun z : MvPolynomial (Fin n) ℤ =>
    z.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin n => 2 * i.val)))
    (Amrr.regroup n N)).trans (Amrr.truncate_error n))
