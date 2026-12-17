import AstraLive.Defs

namespace StrictMPF

private theorem twist_simple {V : Type} (σ : V → V) (inv : Function.Involutive σ)
    (M : Matrix V V ℕ) (c : Compatible σ M) : Simple (twist σ M) := by
  refine ⟨?_, fun x y => c.2.1 (σ x) y, fun x => c.2.2.1 x⟩
  intro x y
  change M (σ x) y = M (σ y) x
  rw [c.1, ← c.2.2.2 y (σ x), inv x]

theorem twist_product {V : Type} [Fintype V] (σ : V → V) (inv : Function.Involutive σ)
    (D T : Matrix V V ℕ) (cd : Compatible σ D) (ct : Compatible σ T) :
    Simple (twist σ D) ∧ Simple (twist σ T) ∧ twist σ D * twist σ T = D * T := by
  refine ⟨twist_simple σ inv D cd, twist_simple σ inv T ct, ?_⟩
  let e : V ≃ V := ⟨σ, σ, inv, inv⟩
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc
    _ = ∑ z, D x (e z) * T (e z) y := by
      apply Finset.sum_congr rfl
      intro z _
      change D (σ x) z * T (σ z) y = D x (σ z) * T (σ z) y
      rw [← cd.2.2.2 x (σ z), inv z]
    _ = _ := Equiv.sum_comp e (fun z => D x z * T z y)

end StrictMPF
