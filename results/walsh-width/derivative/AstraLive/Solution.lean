import AstraLive.Derivative

open Polynomial

theorem WalshWidth.specialized_derivative
    {K I J : Type*} [Field K] [Fintype I]
    (B : I → J → Polynomial K) (g : J → Polynomial K)
    (indep : LinearIndependent K (fun i : I => fun j : J => (B i j).eval 0))
    (vanish : ∀ j, (g j).eval 0 = 0)
    (q : Polynomial K) (hq : q ≠ 0) (p : I → Polynomial K)
    (rel : ∀ j, q * g j = ∑ i : I, p i * B i j) :
    (fun j : J => (derivative (g j)).eval 0) ∈
      Submodule.span K (Set.range (fun i : I => fun j : J => (B i j).eval 0)) := by
  exact WalshWidth.derivative_aux B g indep vanish q hq p rel
