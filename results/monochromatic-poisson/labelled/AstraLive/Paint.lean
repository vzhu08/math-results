import AstraLive.ColourModel

open Finset Real
namespace Colour
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]


namespace PaintAux
open scoped Classical

/-- Repainting forgets exactly the colors on the non-anchor vertices.
Store those colors separately to obtain a bijection. -/
theorem fibers (c : ℕ) (e : Finset V) (a : V) (ha : a ∈ e)
    (F : (V → Fin c) → ℝ) :
    (∑ x : V → Fin c, F (fun v => if v ∈ e then x a else x v)) =
      (c:ℝ)^(e.card - 1) * ∑ y : V → Fin c with same e y, F y := by
  let D := e.erase a
  let out (x : V → Fin c) : (V → Fin c) × (D → Fin c) :=
    (fun v => if v ∈ e then x a else x v, fun v => x v)
  let restore (t : (V → Fin c) × (D → Fin c)) (v : V) :=
    if h : v ∈ D then t.2 ⟨v, h⟩ else t.1 v
  calc
    _ = ∑ y : V → Fin c with same e y, ∑ _ : D → Fin c, F y := by
      rw [← sum_product']
      refine sum_bij' (fun x _ => out x) (fun t _ => restore t) ?_
        (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro x _
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
        intro u hu v hv
        simp [out, hu, hv]
      · intro x _
        funext v
        by_cases h : v ∈ e
        · by_cases he : v = a
          · subst v
            simp [restore, out, D]
          · simp [restore, out, D, h, he]
        · simp [restore, out, D, h]
      · intro t ht
        have hs := (mem_filter.mp (mem_product.mp ht).1).2
        apply Prod.ext
        · funext v
          by_cases h : v ∈ e
          · simpa [out, restore, D, h] using hs a ha v h
          · simp [out, restore, D, h]
        · funext v
          simp [out, restore, v.property]
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_coe, D, card_erase_of_mem ha, nsmul_eq_mul, Nat.cast_pow, mul_sum]

theorem conditioned (c : ℕ) (hc : 2 ≤ c) (e : Finset V) (a : V) (ha : a ∈ e)
    (F : (V → Fin c) → ℝ) :
    avg (fun x => if same e x then F x else 0) =
      prob c e * avg (fun x : V → Fin c => F (fun v => if v ∈ e then x a else x v)) := by
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  unfold avg prob
  rw [← sum_filter, fibers c e a ha, ← mul_div_assoc, ← mul_assoc,
    one_div_mul_cancel (pow_ne_zero _ hc'), one_mul]

end PaintAux

open scoped Classical in
theorem same_mass (c : ℕ) (hc : 2 ≤ c) (e : Finset V) (he : e.Nonempty) :
    avg (fun x : V → Fin c => if same e x then (1 : ℝ) else 0) = prob c e := by
  obtain ⟨a, ha⟩ := he
  have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  have h : avg (fun _ : V → Fin c => (1:ℝ)) = 1 := by
    simp only [avg, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, mul_one]
    exact div_self (pow_ne_zero _ hc')
  simpa only [h, mul_one] using PaintAux.conditioned c hc e a ha (fun _ => 1)

theorem repaint (c : ℕ) (hc : 2 ≤ c) (E : I → Finset V) (a : I → V)
    (ha : ∀ i, a i ∈ E i) :
    Palm (hits (c := c) E) (paint E a) (rate c E) := by
  classical
  intro i F
  refine Eq.trans ?_ (PaintAux.conditioned c hc (E i) (a i) (ha i) F)
  apply congrArg avg
  funext x
  by_cases h : same (E i) x <;> simp [hits, h]

end Colour
