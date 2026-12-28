import AstraLive.GrowthExpandSeries
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.DFinsupp

noncomputable section
namespace NonnegativeControl.GrowthExpansion
open scoped Matrix.Norms.Operator ComplexConjugate
open Matrix NormedSpace OscMatrix

variable {n : ℕ}

lemma conj_eigen {A : Sq n ℝ} {z : ℂ} (hz : eigen A z) : eigen A (star z) := by
  obtain ⟨v,hv,he⟩ := hz
  refine ⟨fun i => conj (v i), ?_, ?_⟩
  · intro h
    apply hv
    funext i
    have h' : conj (v i) = 0 := congrFun h i
    simpa using congrArg (conj : ℂ → ℂ) h'
  · intro i
    change _ = conj z * conj (v i)
    simpa [map_sum] using congrArg (conj : ℂ → ℂ) (he i)

lemma decomposition (A : Sq n ℝ) (L : Finset ℂ) (hl : ∀ z, eigen A z → z ∈ L)
    (x : Fin n → ℂ) :
    ∃ v : ℂ → Fin n → ℂ, (∑ z ∈ L, v z) = x ∧
      ∀ z, ((liftM A - z • (1 : Sq n ℂ))^n).mulVec (v z) = 0 := by
  let F : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (liftM A)
  have htop : (⨆ z ∈ L, F.maxGenEigenspace z) = ⊤ := by
    apply top_unique
    rw [← F.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun z => ?_
    by_cases h : F.maxGenEigenspace z = ⊥
    · rw [h]
      exact bot_le
    · rw [F.maxGenEigenspace_eq_genEigenspace_finrank] at h
      have hz := Module.End.hasEigenvalue_of_hasGenEigenvalue
        (Module.End.hasGenEigenvalue_iff.mpr h)
      obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
      have he : eigen A z := ⟨v, hv.2, fun i => congrFun hv.apply_eq_smul i⟩
      exact le_iSup_of_le z (le_iSup_of_le (hl z he) le_rfl)
  have hmem : x ∈ ⨆ z ∈ L, F.maxGenEigenspace z := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨u,hu⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).mp hmem
  refine ⟨fun z => u z, hu, ?_⟩
  intro z
  let y : Fin n → ℂ := u z
  have hv : y ∈ F.maxGenEigenspace z := (u z).property
  rw [F.maxGenEigenspace_eq_genEigenspace_finrank, Module.finrank_pi, Fintype.card_fin,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker] at hv
  rw [← Matrix.toLin'_apply, Matrix.toLin'_pow, map_sub, map_smul, Matrix.toLin'_one]
  exact hv

end NonnegativeControl.GrowthExpansion

namespace NonnegativeControl
open scoped Matrix.Norms.Operator
open OscMatrix GrowthExpansion

theorem growth_expand {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : Finset ℂ, (∀ z ∈ L, eigen A z) ∧ (∀ z ∈ L, star z ∈ L) ∧
    ∀ (B : Fin n → ℝ) (p : (Fin n → ℝ) →L[ℝ] ℝ),
      ∃ P : ℂ → Polynomial ℂ, (∀ z ∈ L, (P z).natDegree ≤ n) ∧
        ∀ t : ℝ, (p (ray A B t) : ℂ) =
          ∑ z ∈ L, Complex.exp (z*t) * (P z).eval (t:ℂ) := by
  let L := (liftM A).charpoly.roots.toFinset
  have hl (z : ℂ) : z ∈ L ↔ eigen A z :=
    Multiset.mem_toFinset.trans (root_iff A z)
  refine ⟨L, fun z => (hl z).mp, fun z hz => (hl _).mpr (conj_eigen ((hl z).mp hz)), ?_⟩
  intro B p
  obtain ⟨v,hv,hzero⟩ := decomposition A L (fun z => (hl z).mpr) (liftV B)
  refine ⟨fun z => poly (liftM A - z • 1) (liftP p) (v z),
    fun z _ => (GrowthExpansion.degree hn _ _ _).le, ?_⟩
  intro t
  have h := lift_sequence A p B t 1
  rw [Nat.cast_one, one_mul, pow_one] at h
  rw [ray, h, ← hv, Matrix.mulVec_sum, map_sum]
  exact Finset.sum_congr rfl fun z _ => exp_poly (liftM A) (liftP p) (v z) z (hzero z) t

end NonnegativeControl
