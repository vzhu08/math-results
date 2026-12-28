import AstraLive.Classify

noncomputable section
namespace GraphPolynomial

variable {n : ℕ}

def pair (i j : Fin n) : Pair n := (min i j, max i j)

def triangle (A : Mat n) : Prop :=
  ∃ f : Fin 3 → Fin n, Function.Injective f ∧
    edges A = {pair (f 0) (f 1), pair (f 1) (f 2), pair (f 2) (f 0)}

def claw (A : Mat n) : Prop :=
  ∃ f : Fin 4 → Fin n, Function.Injective f ∧
    edges A = {pair (f 0) (f 1), pair (f 0) (f 2), pair (f 0) (f 3)}

def collide (A B : Mat n) : Prop := agree A B ∧ A.charpoly ≠ B.charpoly

def active (A : Mat n) := Finset.univ.filter fun i => (star A i).Nonempty

def alternate (A : Mat n) (k : ℕ) : Prop :=
  ∃ e ∈ edges A, 0 < (del A e ^ k) e.1 e.2

def four (A : Mat n) : Prop := ∀ e ∈ edges A, score A e = 4

end GraphPolynomial
