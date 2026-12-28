import AstraLive.GraphBase

noncomputable section
namespace GraphPolynomial
open Matrix Polynomial

variable {n : ℕ} {A : Mat n} {S : Finset (Fin n)}

lemma val_isolate (ha : Simple A) (h : Isolate A S) : val A S = 0 := by
  obtain ⟨x, hx, he⟩ := h
  have hz : ∀ j, core A S x j = 0 := by
    intro j
    by_cases hj : j ∈ S
    · have hzero : A x j = 0 := by
        rcases ha.2.2 x j with h | h
        · exact h
        · have hh : j ∈ nbr A S x := Finset.mem_filter.mpr ⟨hj, h⟩
          rw [he] at hh
          exact (Finset.notMem_empty j hh).elim
      simp [core, hx, hj, hzero]
    · have hne : x ≠ j := by rintro rfl; contradiction
      simp [core, hj, hne]
  rw [val, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ x) (hz (σ x))

lemma val_empty (A : Mat n) : val A ∅ = 1 := by
  have he : core A ∅ = 1 := by
    ext i j
    simp [core, Matrix.one_apply]
  rw [val, he, Matrix.det_one]

lemma val_univ (A : Mat n) : A.charpoly.coeff 0 = val A Finset.univ := by
  rw [Matrix.charpoly, ← constantCoeff_apply, RingHom.map_det, val]
  congr 1
  ext i j
  change constantCoeff (A.charmatrix i j) = core A Finset.univ i j
  by_cases h : i = j
  · subst j
    simp [core, Matrix.charmatrix_apply_eq]
  · simp [core, Matrix.charmatrix_apply_ne _ _ _ h]

lemma val_pin (A : Mat n) (e : Pair n) (he : e ∈ edges A) :
    (pin A e).charpoly.coeff 2 = val A (Finset.univ \ ends e) := by
  have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2.1.ne
  let M : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of fun i j =>
    if i ∈ ends e then if i = j then 1 else 0 else (pin A e).charmatrix i j
  let d (i : Fin n) : ℤ[X] := if i ∈ ends e then X else 1
  have hfac : (pin A e).charmatrix = Matrix.diagonal d * M := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i ∈ ends e
    · have hz : pin A e i j = 0 := by
        simp [ends] at hi
        rcases hi with h | h <;> simp [pin, h]
      by_cases hij : i = j
      · subst j
        simp [Matrix.charmatrix_apply_eq, hz, M, d, hi]
      · simp [hz, M, d, hi, hij]
    · simp [M, d, hi]
  have hdet : (Matrix.diagonal d).det = X ^ 2 := by
    rw [Matrix.det_diagonal]
    unfold d
    rw [Finset.prod_ite_mem _ _ (fun _ => (X : ℤ[X])), Finset.univ_inter]
    simp [ends, hne, sq]
  have hconst : constantCoeff.mapMatrix M = core A (Finset.univ \ ends e) := by
    ext i j
    change constantCoeff (M i j) = core A (Finset.univ \ ends e) i j
    by_cases hi : i ∈ ends e
    · by_cases hij : i = j
      · subst j
        simp [M, core, hi]
      · simp [M, core, hi, hij]
    · by_cases hj : j ∈ ends e
      · have hij : i ≠ j := by rintro rfl; contradiction
        have hz : pin A e i j = 0 := by
          simp [ends] at hj
          rcases hj with h | h <;> simp [pin, h]
        simp [M, hi, hj, core, hij, hz]
      · have hA : pin A e i j = A i j := by
          simp [ends] at hi hj
          simp [pin, hi, hj]
        by_cases hij : i = j
        · subst j
          simp [M, hi, core, Matrix.charmatrix_apply_eq, hA]
        · simp [M, hi, hj, core, Matrix.charmatrix_apply_ne _ _ _ hij, hA]
  rw [Matrix.charpoly, hfac, Matrix.det_mul, hdet, mul_comm, coeff_mul_X_pow',
    ite_eq_left (le_refl 2), Nat.sub_self, ← constantCoeff_apply, RingHom.map_det, hconst, val]

/-- After swapping the leaf and its neighbor, only permutations fixing both
indices can contribute. The signs of the two forced entries cancel. -/
private lemma det_forced (B D : Mat n) {x y : Fin n} (hne : x ≠ y)
    (hcol : ∀ i, B i x = if i = x then -1 else 0)
    (hrow : ∀ j, B y j = if j = y then -1 else 0)
    (hD : ∀ i j, j = x ∨ j = y → D i j = if i = j then 1 else 0)
    (hrest : ∀ i j, i ≠ x → i ≠ y → j ≠ x → j ≠ y → B i j = D i j) :
    B.det = D.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  by_cases hfix : σ x = x
  · by_cases hfy : σ y = y
    · have hy : y ∈ (Finset.univ : Finset (Fin n)).erase x :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hprod :
          (∏ i ∈ (Finset.univ.erase x).erase y, B (σ i) i) =
            ∏ i ∈ (Finset.univ.erase x).erase y, D (σ i) i := by
        apply Finset.prod_congr rfl
        intro i hi
        have hiy := (Finset.mem_erase.mp hi).1
        have hix := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        exact hrest _ _ (fun h => hix (σ.injective (h.trans hfix.symm)))
          (fun h => hiy (σ.injective (h.trans hfy.symm))) hix hiy
      rw [← Finset.prod_erase_mul _ (fun i => B (σ i) i) (Finset.mem_univ x),
        ← Finset.prod_erase_mul _ (fun i => D (σ i) i) (Finset.mem_univ x),
        ← Finset.prod_erase_mul _ (fun i => B (σ i) i) hy,
        ← Finset.prod_erase_mul _ (fun i => D (σ i) i) hy, hprod,
        hfix, hfy, hcol, hrow, hD x x (Or.inl rfl), hD y y (Or.inr rfl)]
      simp
    · obtain ⟨j, hj⟩ := σ.surjective y
      have hne' : j ≠ y := by rintro rfl; contradiction
      have hz : B (σ j) j = 0 := by simp [hj, hrow, hne']
      have hz' : D (σ y) y = 0 := by rw [hD _ _ (Or.inr rfl)]; simp [hfy]
      rw [Finset.prod_eq_zero (f := fun i => B (σ i) i) (Finset.mem_univ j) hz,
        Finset.prod_eq_zero (f := fun i => D (σ i) i) (Finset.mem_univ y) hz']
  · have hz : B (σ x) x = 0 := by simp [hcol, hfix]
    have hz' : D (σ x) x = 0 := by rw [hD _ _ (Or.inl rfl)]; simp [hfix]
    rw [Finset.prod_eq_zero (f := fun i => B (σ i) i) (Finset.mem_univ x) hz,
      Finset.prod_eq_zero (f := fun i => D (σ i) i) (Finset.mem_univ x) hz']

lemma val_leaf (ha : Simple A) {x y : Fin n} (hx : x ∈ S) (he : nbr A S x = {y}) :
    val A S = -val A (S \ {x,y}) := by
  have hym : y ∈ nbr A S x := by rw [he]; exact Finset.mem_singleton_self y
  obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp hym
  have hne : x ≠ y := by
    rintro rfl
    rw [ha.1] at hxy
    contradiction
  have hleaf (j : Fin n) : core A S x j = if j = y then -1 else 0 := by
    by_cases hj : j = y
    · subst j
      simp [core, hx, hy, hxy]
    · by_cases hS : j ∈ S
      · have hz : A x j = 0 := by
          rcases ha.2.2 x j with h | h
          · exact h
          · have hm : j ∈ nbr A S x := Finset.mem_filter.mpr ⟨hS, h⟩
            rw [he] at hm
            exact (hj (Finset.mem_singleton.mp hm)).elim
        simp [core, hx, hS, hj, hz]
      · have hne' : x ≠ j := by rintro rfl; contradiction
        simp [core, hS, hj, hne']
  have hdet :
      ((core A S).submatrix (Equiv.swap x y) id).det = (core A (S \ {x,y})).det := by
    apply det_forced _ _ hne
    · intro i
      have hsym (k : Fin n) : core A S k x = core A S x k := by
        simp only [core, Matrix.of_apply, ha.2.1 k x, and_comm (a := k ∈ S) (b := x ∈ S),
          eq_comm (a := k) (b := x)]
      rw [Matrix.submatrix_apply, id_eq, hsym, hleaf]
      have hs : Equiv.swap x y i = y ↔ i = x := by
        rw [← (Equiv.swap x y).injective.eq_iff (a := i) (b := x)]
        simp
      simp only [hs]
    · intro j
      rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_right, hleaf]
    · intro i j hj
      rcases hj with rfl | rfl <;> simp [core]
    · intro i j hix hiy hjx hjy
      rw [Matrix.submatrix_apply, id_eq, Equiv.swap_apply_of_ne_of_ne hix hiy]
      simp [core, hix, hiy, hjx, hjy]
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hne] at hdet
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hdet
  exact neg_eq_iff_eq_neg.mp hdet

end GraphPolynomial
