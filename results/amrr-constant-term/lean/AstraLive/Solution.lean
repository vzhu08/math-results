import AstraLive.Alternating
import AstraLive.Extract
import AstraLive.Leading

open MvPolynomial

theorem Amrr.printed (n : ℕ) :
    let x : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    let N := n * (n - 1) / 2
    let geom := fun z : MvPolynomial (Fin n) ℤ => ∑ k ∈ Finset.range (N + 1), z ^ k
    let ker := (∏ i : Fin n, geom (x i)) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (x j - x i) * geom (x i * x j)
    let ct := fun a : Fin n → ℕ =>
      (ker * ∏ i : Fin n, (1 + x i) ^ a i).coeff
        (Finsupp.equivFunOnFinite.symm (fun i : Fin n => i.val + a i))
    ct (fun i => n - 1 - i.val) = 1 := by
  intro x N geom ker ct
  exact Amrr.extract ker (Amrr.alternating n N) (Amrr.leading n N)
