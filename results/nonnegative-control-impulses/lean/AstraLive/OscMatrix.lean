import AstraLive.OscMatrixRecurrence

namespace NonnegativeControl
open scoped Matrix.Norms.Operator
open OscMatrix

theorem eflow_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    eflow A (s+t) = eflow A s * eflow A t := by
  rw [flow_exp, flow_exp, flow_exp, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)

theorem matrix_facts {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin n → ℝ)
    (hB : LinearIndependent ℝ (fun j : Fin n => (A ^ j.val).mulVec B)) :
    (∀ x : Fin n → ℝ, Continuous (fun s => (eflow A s).mulVec x)) ∧
    (∀ p : (Fin n → ℝ) →L[ℝ] ℝ, (∀ s, p ((eflow A s).mulVec B) = 0) → p = 0) ∧
    AnalyticOnNhd ℝ (fun s => (eflow A s).mulVec B) Set.univ ∧
    ∃ L : List ℂ, L.length = n ∧ L.Pairwise (fun a b => a.im ≤ b.im) ∧
      (∀ z ∈ L, |z.im| ≤ band A) ∧
      ∀ (p : (Fin n → ℝ) →L[ℝ] ℝ) (x : Fin n → ℝ) (δ : ℝ),
        annih (L.map fun z => Complex.exp (δ * z))
          (fun j => (p ((eflow A ((j:ℝ)*δ)).mulVec x) : ℂ)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨L,hlen,hpair,hband,hzero⟩ := root_list A
  exact ⟨fun x => continuousOn_univ.mp (flow_analytic A x).continuousOn,
    flow_separate A B hB, flow_analytic A B, L, hlen, hpair, hband, real_annih A L hzero⟩

end NonnegativeControl
