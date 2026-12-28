import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.NumberTheory.Divisors

theorem SpectralGeometry.Compact :
    let M := Matrix (Fin 2) (Fin 2) ℝ
    let Dg := fun (l : ℝ) (i j : Fin 2) =>
      if i = j then if i = 0 then Real.exp (l / 2) else Real.exp (-(l / 2)) else (0 : ℝ)
    let surface := fun G : Set M =>
      (1 : M) ∈ G ∧ (-1 : M) ∈ G ∧
      (∀ a ∈ G, Matrix.det a = 1) ∧
      (∀ a ∈ G, ∀ b ∈ G, a * b ∈ G) ∧
      (∀ a ∈ G, ∃ b ∈ G, a * b = 1 ∧ b * a = 1) ∧
      (∀ a ∈ G, a ≠ 1 → a ≠ -1 → 2 < |(a 0 0 + a 1 1)|) ∧
      IsClosed G ∧
      (∀ a ∈ G, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ U ∩ G = {a}) ∧
      (∃ K : Set M, IsCompact K ∧ (∀ k ∈ K, Matrix.det k = 1) ∧
        ∀ x : M, Matrix.det x = 1 → ∃ a ∈ G, ∃ k ∈ K, x = a * k)
    let classes := fun (G : Set M) (l : ℝ) =>
      {S : Set M | ∃ a ∈ G,
        2 < (a 0 0 + a 1 1) ∧ (a 0 0 + a 1 1) = 2 * Real.cosh (l / 2) ∧ 0 < l ∧
        (∀ b ∈ G, ∀ n : ℕ, 2 ≤ n → b ^ n ≠ a ∧ b ^ n ≠ -a) ∧
        S = {x : M | ∃ b ∈ G, b * a = x * b}}
    let mult := fun (G : Set M) (l : ℝ) => Set.ncard (classes G l)
    (∀ a : M, Matrix.det a = 1 → ∀ l : ℝ, 0 < l →
      (a 0 0 + a 1 1) = 2 * Real.cosh (l / 2) →
      ∃ x : M, Matrix.det x = 1 ∧ a * x = x * Matrix.of (Dg l)) →
    (∀ G : Set M, surface G →
      (∀ l : ℝ, (classes G l).Finite) ∧
      (∀ T : ℝ, {l : ℝ | l ≤ T ∧ mult G l ≠ 0}.Finite)) := by
  intro M Dg surface classes mult diagonal G hG
  obtain ⟨_, _, hdet, hmul, hinv, _, hclosed, hisol, K, hK, hKdet, hcover⟩ := hG
  have hdisc : IsDiscrete G := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U, hU, _, hsing⟩ := hisol x hx
    exact ⟨U, hU, hsing⟩
  let f : M × ℝ → M := fun p => p.1 * Matrix.of (Dg p.2) * Matrix.adjugate p.1
  have hc : Continuous (fun l : ℝ => Matrix.of (Dg l)) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply, Dg]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      by_cases hi : j = 0
      · simp only [hi, ite_true]
        exact (continuous_id.div_const 2).rexp
      simp only [hi, ite_false]
      exact (continuous_id.div_const 2).neg.rexp
    simp only [hij, ite_false]
    exact continuous_const
  have hf : Continuous f := (continuous_fst.matrix_mul
    (hc.comp continuous_snd)).matrix_mul continuous_fst.matrix_adjugate
  -- Every class up to T meets this finite part of the group.
  let reps (T : ℝ) := G ∩ (f '' (K ×ˢ Set.Icc 0 T))
  have hfin (T : ℝ) : (reps T).Finite :=
    (((hK.prod isCompact_Icc).image hf).inter_left hclosed).finite
      (hdisc.mono Set.inter_subset_left)
  let orb (r : M) := {x : M | ∃ b ∈ G, b * r = x * b}
  have rep {l T : ℝ} (hl : l ≤ T) {S : Set M} (hS : S ∈ classes G l) :
      ∃ r ∈ reps T, S = orb r ∧ 0 < l ∧ Matrix.trace r = 2 * Real.cosh (l / 2) := by
    obtain ⟨a, ha, _, htr, hlp, _, heq⟩ := hS
    obtain ⟨x, hx, hax⟩ := diagonal a (hdet a ha) l hlp htr
    obtain ⟨b, hb, k, hk, rfl⟩ := hcover x hx
    obtain ⟨b', hb', hbb', hb'b⟩ := hinv b hb
    -- Replace the diagonalizer b*k by its compact factor k.
    let r := b' * a * b
    have hr : r ∈ G := hmul _ (hmul b' hb' a ha) b hb
    have hrk : r * k = k * Matrix.of (Dg l) := by
      unfold r
      rw [mul_assoc, mul_assoc, hax, ← mul_assoc, ← mul_assoc, hb'b, one_mul]
    have hrep : r ∈ reps T := by
      refine ⟨hr, (k,l), ⟨hk, hlp.le, hl⟩, ?_⟩
      change k * Matrix.of (Dg l) * Matrix.adjugate k = r
      rw [← hrk, mul_assoc, Matrix.mul_adjugate, hKdet k hk, one_smul, mul_one]
    refine ⟨r, hrep, ?_, hlp, ?_⟩
    · rw [heq]
      ext z
      constructor
      · rintro ⟨u, hu, hu'⟩
        refine ⟨u * b, hmul u hu b hb, ?_⟩
        have hbr : b * r = a * b := by
          unfold r
          rw [← mul_assoc, ← mul_assoc, hbb', one_mul]
        rw [mul_assoc, hbr, ← mul_assoc, hu', mul_assoc]
      rintro ⟨u, hu, hu'⟩
      refine ⟨u * b', hmul u hu b' hb', ?_⟩
      have hrb : r * b' = b' * a := by
        unfold r
        rw [mul_assoc, hbb', mul_one]
      rw [mul_assoc, ← hrb, ← mul_assoc, hu', mul_assoc]
    unfold r
    rw [Matrix.trace_mul_comm, ← mul_assoc, hbb', one_mul, Matrix.trace_fin_two, htr]
  have hclasses (l : ℝ) : (classes G l).Finite := by
    apply ((hfin l).image orb).subset
    intro S hS
    obtain ⟨r, hr, hs, _, _⟩ := rep (le_refl l) hS
    exact ⟨r, hr, hs.symm⟩
  refine ⟨hclasses, ?_⟩
  intro T
  let traceLen (l : ℝ) := 2 * Real.cosh (l / 2)
  have hlen (l : ℝ) (hl : l ≤ T ∧ mult G l ≠ 0) :
      0 < l ∧ traceLen l ∈ Matrix.trace '' reps T := by
    obtain ⟨S, hs⟩ := (Set.ncard_pos (hclasses l)).mp (Nat.pos_of_ne_zero hl.2)
    obtain ⟨r, hr, _, hlp, htr⟩ := rep hl.1 hs
    exact ⟨hlp, r, hr, htr⟩
  apply Set.Finite.of_finite_image (f := traceLen)
  · apply ((hfin T).image Matrix.trace).subset
    rintro _ ⟨l, hl, rfl⟩
    exact (hlen l hl).2
  intro u hu v hv he
  have hu' := (hlen u hu).1
  have hv' := (hlen v hv).1
  have hcosh : Real.cosh (u/2) = Real.cosh (v/2) := by
    unfold traceLen at he
    linarith
  have H := Real.cosh_strictMonoOn.injOn
    (show u/2 ∈ Set.Ici 0 by exact (by linarith : 0 ≤ u/2))
    (show v/2 ∈ Set.Ici 0 by exact (by linarith : 0 ≤ v/2)) hcosh
  linarith
