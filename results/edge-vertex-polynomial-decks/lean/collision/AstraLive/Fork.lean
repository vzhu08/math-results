import AstraLive.SparseBase

noncomputable section
namespace GraphPolynomial

variable {n : ℕ}

def fork (x y z : Fin n) : Mat n := Matrix.of fun i j =>
  if (i = x ∧ (j = y ∨ j = z)) ∨ (j = x ∧ (i = y ∨ i = z)) then 1 else 0

theorem fork_poly {n : ℕ} {x y z a b c : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (fork x y z).charpoly = (fork a b c).charpoly := by
  let p := Equiv.swap x a
  have hp : p x = a := Equiv.swap_apply_left _ _
  let q := p.trans (Equiv.swap (p y) b)
  have hq : q x = a := by
    have hne : a ≠ p y := hp ▸ p.injective.ne hxy
    rw [Equiv.trans_apply, hp, Equiv.swap_apply_of_ne_of_ne hne hab]
  have hq' : q y = b := Equiv.swap_apply_left _ _
  let r := q.trans (Equiv.swap (q z) c)
  have hr : r x = a := by
    have hne : a ≠ q z := hq ▸ q.injective.ne hxz
    rw [Equiv.trans_apply, hq, Equiv.swap_apply_of_ne_of_ne hne hac]
  have hr' : r y = b := by
    have hne : b ≠ q z := hq' ▸ q.injective.ne hyz
    rw [Equiv.trans_apply, hq', Equiv.swap_apply_of_ne_of_ne hne hbc]
  have hr'' : r z = c := Equiv.swap_apply_left _ _
  have h : Matrix.reindex r r (fork x y z) = fork a b c := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, fork, Matrix.of_apply,
      Equiv.symm_apply_eq, hr, hr', hr'']
  rw [← h, Matrix.charpoly_reindex]

end GraphPolynomial
