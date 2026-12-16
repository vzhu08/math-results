import AstraLive.OddParametrix

/-! Bilinear reversal for complex test vectors. Unlike the energy pairing,
the transposed kernel identity has no conjugation of the spectral parameter. -/
noncomputable section
namespace YoungRuns

open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace Classical

def barSwap (u : Lattice) : Lattice := by
  refine ⟨fun x => conj (u.val x.swap), (memℓp_gen_iff two_real_pos).mpr ?_⟩
  simp only [Complex.norm_conj]
  exact ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr (lp.hasSum_norm two_real_pos u)).summable

def flipTest (u : Lattice) : Lattice →L[ℂ] ℂ := innerSL ℂ (barSwap u)

theorem flipTest_sum (u v : Lattice) :
    flipTest u v = ∑' x : LatticePoint, u.val x.swap * v.val x := by
  rw [flipTest, innerSL_apply_apply, lp.inner_eq_tsum]
  apply tsum_congr
  intro x
  rw [RCLike.inner_apply']
  change conj (conj (u.val x.swap)) * v.val x = _
  rw [starRingEnd_self_apply]

theorem flipTest_symm (u v : Lattice) : flipTest u v = flipTest v u := by
  rw [flipTest_sum, flipTest_sum, ← (Equiv.prodComm ℤ ℤ).tsum_eq
    (fun x : LatticePoint => v.val x.swap * u.val x)]
  exact tsum_congr fun x => mul_comm _ _

theorem flipTest_mass (v : Lattice) : flipTest mass v = v.val 0 := by
  rw [flipTest_symm, flipTest_sum, tsum_eq_single 0]
  · simp [mass, lp.single_apply]
  · intro x h
    simp [mass, lp.single_apply, h]

def Transposed (A B : Operator) : Prop :=
  ∀ u v, flipTest (A u) v = flipTest u (B v)

theorem Transposed.inverse {A B : Operator} (h : Transposed A B)
    (ha : IsUnit A) (hb : IsUnit B) : Transposed (Ring.inverse A) (Ring.inverse B) := by
  intro u v
  have he := h (Ring.inverse A u) (Ring.inverse B v)
  rw [← mul_apply_eq_comp A, Ring.mul_inverse_cancel _ ha, one_apply_eq_self,
    ← mul_apply_eq_comp B, Ring.mul_inverse_cancel _ hb, one_apply_eq_self] at he
  exact he.symm

def reverseRow : Equiv.Perm Row := Equiv.swap 0 2

theorem direction_reverse (i : Row) : direction (reverseRow i) = -(direction i).swap := by
  fin_cases i <;> decide

theorem translate_transpose (d : LatticePoint) :
    Transposed (translate d) (translate (-d.swap)) := by
  intro u v
  rw [flipTest_sum, flipTest_sum, ← (Equiv.addRight d.swap).tsum_eq
    (fun x : LatticePoint => u.val x.swap * (translate (-d.swap) v).val x)]
  apply tsum_congr
  intro x
  have hq (p : LatticePoint) : Quadrant p.swap ↔ Quadrant p := and_comm
  have he : Quadrant (x.swap + d) ↔ Quadrant (x + d.swap) := by
    rw [← hq (x.swap + d), Prod.swap_add, Prod.swap_swap]
  simp only [Equiv.coe_addRight, translate_apply, Prod.swap_add, add_neg_cancel_right,
    hq, he, and_comm, ite_mul, mul_ite, zero_mul, mul_zero]
  split
  · exact congrArg (fun z : LatticePoint => u.val (x.swap + d) * v.val z)
      (add_neg_cancel_right x d.swap).symm
  · rfl

theorem step_transpose (t : ℂ) (i : Row) :
    Transposed (weightedStep t i) (weightedStep t (reverseRow i)) := by
  intro u v
  rw [weightedStep, weightedStep, direction_reverse, smul_apply, smul_apply,
    flipTest_symm, map_smul, flipTest_symm v, translate_transpose _ u v, map_smul]

theorem oddWeight_den {A : Operator} (ha : ‖A‖ < criticalH) :
    oddRunWeight A * oddRunDen A = A := by
  have h : Commute A (oddRunDen A) :=
    ((Commute.one_right A).add_right (Commute.refl A)).sub_right
      ((Commute.refl A).mul_right (Commute.refl A))
  rw [oddRunWeight, mul_assoc, h.eq, ← mul_assoc,
    Ring.inverse_mul_cancel _ (oddRunDen_unit ha), one_mul]

theorem Transposed.weight {A B : Operator} (h : Transposed A B)
    (ha : ‖A‖ < criticalH) (hb : ‖B‖ < criticalH) :
    Transposed (oddRunWeight A) (oddRunWeight B) := by
  have hd : Transposed (oddRunDen A) (oddRunDen B) := by
    intro u v
    simp only [oddRunDen, sub_apply, add_apply, one_apply_eq_self, mul_apply_eq_comp]
    rw [flipTest_symm, map_sub, map_add, flipTest_symm v u, flipTest_symm v (A u),
      flipTest_symm v (A (A u)), h, h, h, map_sub, map_add]
  intro u v
  obtain ⟨x, rfl⟩ : ∃ x, u = oddRunDen A x := by
    refine ⟨Ring.inverse (oddRunDen A) u, ?_⟩
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ (oddRunDen_unit ha), one_apply_eq_self]
  rw [← mul_apply_eq_comp (oddRunWeight A), oddWeight_den ha, h, hd,
    ← mul_apply_eq_comp (oddRunDen B)]
  rw [oddRunWeight, ← mul_assoc, Ring.mul_inverse_cancel _ (oddRunDen_unit hb), one_mul]

theorem kernelH_transpose {t : ℂ} (ht : ‖t‖ < criticalH) :
    Transposed (kernelH t) (kernelH t) := by
  intro u v
  have h (i : Row) : ‖weightedStep t i‖ < criticalH := (norm_weightedStep _ _).trans_lt ht
  simp only [kernelH, oddWalkKernel, sub_apply, one_apply_eq_self, sum_apply]
  rw [flipTest_symm, map_sub, flipTest_symm v u, map_sum, map_sub, map_sum]
  congr 1
  rw [← Equiv.sum_comp reverseRow (fun i => flipTest u (oddRunWeight (weightedStep t i) v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flipTest_symm]
  exact (step_transpose t i).weight (h _) (h _) u v

theorem H_bilinear_symmetry {t : ℂ} (ht : ‖t‖ < criticalH) (u v : Lattice) :
    flipTest u (resolventH t v) = flipTest v (resolventH t u) := by
  have hu := (H_resolvent_sum ht).1
  rw [flipTest_symm v]
  exact ((kernelH_transpose ht).inverse hu hu u v).symm

def latticeTest {V : Type} [AddCommGroup V] [Module ℂ V] (embed : V →ₗ[ℂ] Lattice) (x : V) :=
  flipTest (embed x)

theorem H_symmetric_germ {V : Type} [AddCommGroup V] [Module ℂ V]
    (embed : V →ₗ[ℂ] Lattice) :
    Correction.SymmetricGerm (pairInverse localInverseH embed (latticeTest embed)) := by
  intro x y
  filter_upwards [Ioo_mem_nhdsGT criticalH_positive] with s hs
  exact H_bilinear_symmetry ((H_real_radius hs).trans_lt (sub_lt_self _ hs.1)) (embed x) (embed y)

theorem conjecture1b_of_lattice_approximation {V : Type} [AddCommGroup V] [Module ℂ V]
    {D : Correction V} {embed : V →ₗ[ℂ] Lattice} {K : ℝ → V → Lattice}
    (ha : D.Approximation embed (latticeTest embed) localKernelH K)
    (L : D.LeadingData) (he : embed L.o = mass) :
    Conjecture1b := by
  refine conjecture1b_of_parametrix ha (H_symmetric_germ embed) L he ?_
  intro z
  rw [latticeTest, he, flipTest_mass]

end YoungRuns
