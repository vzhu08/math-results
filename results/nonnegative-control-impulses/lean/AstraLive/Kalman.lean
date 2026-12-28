import AstraLive.KalmanCurve

namespace NonnegativeControl
open Kalman

theorem cyclic
    (d : ℕ) (α : Fin d → ℝ) (hinj : Function.Injective α)
    (ha : ∀ j, 1 / 4 < α j ∧ α j < 1 / 2)
    (hirr : 0 < d → ∃ j, Irrational (α j)) (K : ℕ) (hK : 0 < K) :
    let V := ℝ × (Option (Fin d) → ℂ)
    let B : V := (1, fun _ => 1)
    let β := fun j : Option (Fin d) => Option.elim j (1 : ℝ) (fun i => K + α i)
    let eig := fun j => (-1 : ℂ) + β j * Complex.I
    let A := fun v : V => (-v.1, fun j => eig j * v.2 j)
    let E := fun (s : ℝ) (v : V) =>
      (Real.exp (-s) * v.1, fun j => Complex.exp (s * eig j) * v.2 j)
    let curve := fun s => E s B
    LinearIndependent ℝ (fun j : Fin (3 + 2*d) => A^[j.val] B) ∧
    (0 < d → ∀ s t c : ℝ, 0 ≤ s → 0 ≤ t → 0 < c → curve s = c • curve t → s = t) ∧
    AnalyticOnNhd ℝ curve Set.univ ∧
    (∀ p : V →L[ℝ] ℝ, (∀ s, p (curve s) = 0) → p = 0) := by
  intro V B β eig A E curve
  have hβ (j : Option (Fin d)) : (eig j).im = β j := by simp [eig]
  have big (j : Fin d) : 1 < (K : ℝ) + α j := by
    have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith [(ha j).1]
  have inj : Function.Injective (fun j => (eig j).im) := by
    intro i j h
    change (eig i).im = (eig j).im at h
    rw [hβ, hβ] at h
    cases i <;> cases j
    · rfl
    · exact (ne_of_lt (big _) h).elim
    · exact (ne_of_gt (big _) h).elim
    · exact congrArg some (hinj (add_left_cancel h))
  have pos (j) : 0 < (eig j).im := by
    rw [hβ]
    cases j with
    | none => exact zero_lt_one
    | some j => exact zero_lt_one.trans (big j)
  have card : 1 + 2 * Fintype.card (Option (Fin d)) = 3 + 2*d := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have hli := independent inj pos card
  have iter (n : ℕ) : A^[n] B = moment eig n := Kalman.iterate eig n
  have eq : curve = traj eig := by
    funext s
    simp [curve, E, B, traj]
  rw [eq]
  refine ⟨?_, ?_, analytic eig, separate_curve card hli⟩
  · simp only [iter]
    exact hli
  · intro hd s t c _ _ _ h
    obtain ⟨j,hj⟩ := hirr hd
    apply no_rays none (some j) (hβ none) _ h
    rw [hβ]
    exact hj.natCast_add K

end NonnegativeControl
