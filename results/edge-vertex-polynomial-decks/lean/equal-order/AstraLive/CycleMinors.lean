import AstraLive.CyclePaths
import AstraLive.Leaf

open Matrix Finset
noncomputable section
namespace GraphPolynomial.CycleAux

variable {n : ℕ} {A : Mat n} {S : Finset (Fin n)} {x y z : Fin n}

-- With one forced row, entries of the matching column are immaterial.
lemma forced (B D : Mat n) (x : Fin n)
    (hb : B x = Pi.single x 1) (hd : D x = Pi.single x 1)
    (h : ∀ i j, i ≠ x → j ≠ x → B i j = D i j) : B.det = D.det := by
  rw [← det_transpose B, ← det_transpose D, det_apply', det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply]
  congr 1
  by_cases hs : σ x = x
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i = x
    · subst i
      rw [hb, hd]
    exact h i (σ i) hi (by simpa only [hs] using σ.injective.ne hi)
  rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hb, hs]),
    Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hd, hs])]

lemma erase_row (A : Mat n) (S : Finset (Fin n)) (x : Fin n) :
    core A (S.erase x) x = Pi.single x 1 := by
  funext j
  simp [core, Pi.single_apply, eq_comm]

lemma off_erase (A : Mat n) (S : Finset (Fin n)) (x : Fin n)
    {i j : Fin n} (hi : i ≠ x) (hj : j ≠ x) :
    core A S i j = core A (S.erase x) i j := by
  simp [core, hi, hj]

def minor (A : Mat n) (S : Finset (Fin n)) (x y : Fin n) :=
  ((core A S).updateRow y (Pi.single x 1)).det

lemma same_minor (A : Mat n) (S : Finset (Fin n)) (x : Fin n) :
    minor A S x x = val A (S.erase x) := by
  apply forced _ _ x _ (erase_row A S x)
  · intro i j hi hj
    rw [updateRow_ne hi, off_erase A S x hi hj]
  funext j
  simp [updateRow_apply]

lemma core_row (ha : Simple A) (hx : x ∈ S) (j : Fin n) :
    core A S x j = if j ∈ nbr A S x then -1 else 0 := by
  by_cases hj : j ∈ S
  · rcases ha.2.2 x j with h | h <;> simp [core, mem_nbr, hx, hj, h]
  have hxj : x ≠ j := by rintro rfl; contradiction
  simp [core, mem_nbr, hx, hj, hxj]

-- Moving the endpoint row across the first edge cancels the minus sign.
lemma shift_minor (ha : Simple A) (hx : x ∈ S) (hxy : x ≠ y) (hz : nbr A S x = {z}) :
    minor A S x y = minor A (S.erase x) z y := by
  let B := (core A S).updateRow y (Pi.single x 1)
  let D := (core A (S.erase x)).updateRow y ((-1 : ℤ) • Pi.single z 1)
  have he : (B.submatrix (Equiv.swap x y) id).det = D.det := by
    apply forced _ _ x
    · funext j
      simp [B, updateRow_apply]
    · rw [show D x = core A (S.erase x) x from updateRow_ne hxy]
      exact erase_row _ _ _
    intro i j hi hj
    by_cases hiy : i = y
    · subst i
      by_cases hjz : j = z <;>
        simp [B, D, updateRow_apply, hxy, core_row ha hx, hz, hjz]
    simp [B, D, updateRow_apply, hiy, Equiv.swap_apply_of_ne_of_ne hi hiy,
      off_erase A S x hi hj]
  rw [det_permute, Equiv.Perm.sign_swap hxy] at he
  unfold D at he
  rw [det_updateRow_smul] at he
  simpa [B, minor] using he

lemma path_minor (ha : Simple A) (p : Chain A S x y) : minor A S x y = 1 := by
  induction S using Finset.strongInductionOn generalizing x y with
  | _ S ih =>
    by_cases h : x = y
    · subst y
      rw [same_minor, p.singleton ha, erase_singleton, val_empty]
    obtain ⟨z,hz,hp⟩ := p.step ha h
    rw [shift_minor ha p.left h hz]
    exact ih _ (erase_ssubset p.left) hp

-- A forced column leaves a path minor after a single row transposition.
lemma collapse (A : Mat n) (S : Finset (Fin n)) (hxy : x ≠ y) (hxz : x ≠ z) :
    (((core A S).updateRow x (Pi.single y 1)).updateCol x (Pi.single z 1)).det =
      -minor A (S.erase x) y z := by
  let B := ((core A S).updateRow x (Pi.single y 1)).updateCol x (Pi.single z 1)
  let D := (core A (S.erase x)).updateRow z (Pi.single y 1)
  have he : (B.submatrix (Equiv.swap x z) id).det = D.det := by
    rw [← det_transpose, ← det_transpose D]
    apply forced _ _ x
    · funext i
      by_cases hix : i = x
      · subst i
        simp [B]
      by_cases hiz : i = z
      · subst i
        simp [B, hxz, hxz.symm]
      simp [B, Equiv.swap_apply_of_ne_of_ne hix hiz, hix, hiz]
    · funext i
      by_cases hiz : i = z
      · subst i
        simp [D, updateRow_apply, hxz.symm, hxy]
      simp [D, updateRow_apply, hiz, core, Pi.single_apply]
    intro j i hj hi
    by_cases hiz : i = z
    · subst i
      simp [B, D, updateRow_apply, hj]
    simp [B, D, updateRow_apply, hi, hj, hiz,
      Equiv.swap_apply_of_ne_of_ne hi hiz, off_erase A S x hi hj]
  rw [det_permute, Equiv.Perm.sign_swap hxz] at he
  simpa [B, D, minor, neg_eq_iff_eq_neg] using he


lemma cycle_row (ha : Simple A) (hx : x ∈ S) (hyz : y ≠ z)
    (hr : nbr A S x = {y,z}) :
    core A S x = (-1 : ℤ) • (Pi.single y 1 + Pi.single z 1) := by
  funext j
  rw [core_row ha hx, hr]
  by_cases hj : j = y
  · subst j
    simp [hyz]
  by_cases hj' : j = z <;> simp [hj, hj', hyz.symm]

lemma cycle_col (ha : Simple A) (hx : x ∈ S) (hyz : y ≠ z)
    (hr : nbr A S x = {y,z}) {w : Fin n} (hxw : x ≠ w) :
    ((core A S).updateRow x (Pi.single w 1)).det =
      minor A (S.erase x) w y + minor A (S.erase x) w z := by
  have hxy : x ≠ y := fun h => not_self ha x S (by rw [hr]; simp [h])
  have hxz : x ≠ z := fun h => not_self ha x S (by rw [hr]; simp [h])
  let B := (core A S).updateRow x (Pi.single w 1)
  have he : (fun i => B i x) = (-1 : ℤ) • (Pi.single y 1 + Pi.single z 1) := by
    rw [← cycle_row ha hx hyz hr]
    funext i
    by_cases hi : i = x
    · subst i
      simp [B, hxw, core, hx, ha.1]
    simp [B, hi, core, hx, Ne.symm hi, ha.2.1 i x]
  change B.det = _
  rw [← updateCol_eq_self B x, he, det_updateCol_smul, det_updateCol_add]
  unfold B
  rw [collapse A S hxw hxy, collapse A S hxw hxz]
  ring

lemma cycle_expand (ha : Simple A) (hx : x ∈ S) (hyz : y ≠ z)
    (hr : nbr A S x = {y,z}) (p : Chain A (S.erase x) y z) :
    val A S = -val A ((S.erase x).erase y) - val A ((S.erase x).erase z) - 2 := by
  have hxy : x ≠ y := (mem_erase.mp p.left).1.symm
  have hxz : x ≠ z := (mem_erase.mp p.right).1.symm
  rw [val, ← updateRow_eq_self (core A S) x, cycle_row ha hx hyz hr, det_updateRow_smul,
    det_updateRow_add, cycle_col ha hx hyz hr hxy, cycle_col ha hx hyz hr hxz,
    path_minor ha p, path_minor ha p.flip, same_minor, same_minor]
  ring

end GraphPolynomial.CycleAux
