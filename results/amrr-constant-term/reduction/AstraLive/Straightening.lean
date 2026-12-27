import AstraLive.Eliminate
import AstraLive.ExpandLeft
import AstraLive.Prefix

open MvPolynomial Finset

theorem Amrr.straightening (r d s : ℕ) (hs : s < d)
    (p w : Polynomial ℚ) (c : Fin r → ℚ)
    (A : MvPolynomial (Fin r) ℚ)
    (halt : ∀ i j : Fin r, i ≠ j → MvPolynomial.rename (Equiv.swap i j) A = -A) :
    let x : Fin r → MvPolynomial (Fin r) ℚ := MvPolynomial.X
    let a := fun i => p.eval₂ MvPolynomial.C (x i)
    let b := fun i => (x i) ^ d
    let u := fun i => w.eval₂ MvPolynomial.C (x i)
    let e := Finsupp.equivFunOnFinite.symm (fun i : Fin r => s + d * i.val)
    (A * ∏ j : Fin r, ((1 - b j * u j) *
      ∏ i ∈ Finset.univ.filter (fun i => i < j), (a j - b j * u i * a i))).coeff e =
    (A * ∏ j : Fin r, (a j - MvPolynomial.C (c j) * b j) ^ j.val).coeff e := by
  intro x a b u e
  let L (j : Fin r) := (1 - b j * u j) * ∏ i ∈ Iio j, (a j - b j * u i * a i)
  let R (j : Fin r) := (a j - C (c j) * b j) ^ j.val
  let G (j : Fin r) := a j ^ j.val
  have recast (j : Fin r) : univ.filter (fun i => i < j) = Iio j := by ext; simp
  simp only [recast]
  change (A * ∏ j, L j).coeff e = (A * ∏ j, R j).coeff e
  have ha (j i t : Fin r) : rename (Equiv.swap i j) (a t) = a (Equiv.swap i j t) :=
    Amrr.swap_poly p i j t
  have hu (j i t : Fin r) : rename (Equiv.swap i j) (u t) = u (Equiv.swap i j t) :=
    Amrr.swap_poly w i j t
  have anti (F : Fin r → MvPolynomial (Fin r) ℚ) (j : Fin r)
      (hfix : ∀ i : Fin r, i < j → ∀ t : Fin r, j < t → rename (Equiv.swap i j) (F t) = F t) :
      ∀ i : Fin r, i < j → rename (Equiv.swap i j) (A * ∏ t ∈ Ioi j, F t) = -(A * ∏ t ∈ Ioi j, F t) := by
    intro i hij
    rw [map_mul, halt i j hij.ne, neg_mul, map_prod]
    have hf : (∏ t ∈ Ioi j, rename (Equiv.swap i j) (F t)) = ∏ t ∈ Ioi j, F t :=
      prod_congr rfl (fun t ht => hfix i hij t (mem_Ioi.mp ht))
    rw [hf]
  trans (A * ∏ j, G j).coeff e
  · apply Amrr.replace_from_left A e L G
    intro j
    have hB := anti L j (fun i hij t hjt => Amrr.later_left j t i hij hjt a u d (ha j i) (hu j i))
    obtain ⟨E, z, h0, hE, h⟩ := Amrr.expand_left j a u (b j) (ha j) (hu j)
    change L j = _ at h
    rw [h]
    exact Amrr.eliminate d s hs j a (ha j) _ hB E z h0 hE
  · symm
    apply Amrr.replace_from_left A e R G
    intro j
    have hB := anti R j (by
      intro i hij t hjt
      have ht := Equiv.swap_apply_of_ne_of_ne (hij.trans hjt).ne' hjt.ne'
      simp only [R, map_pow, map_sub, ha, map_mul, rename_C, b, x, rename_X, ht])
    obtain ⟨E, z, h0, hE, h⟩ := Amrr.expand_right j (a j) (b j) (c j)
    change R j = _ at h
    rw [h]
    exact Amrr.eliminate d s hs j a (ha j) _ hB E z h0 hE
