import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

inductive Level (k : ℕ)
  | bottom
  | branch (i : Fin k)
  | top
  deriving DecidableEq

def Level.rel {k : ℕ} : Level k → Level k → Prop
  | .bottom, _ => True
  | _, .top => True
  | .branch i, .branch j => i = j
  | _, _ => False

def expect : List ℝ → (List Bool → ℝ) → ℝ
  | [], f => f []
  | p :: ps, f =>
      (1-p)*expect ps (fun u => f (false :: u)) +
        p*expect ps (fun u => f (true :: u))

noncomputable def labelMass {k : ℕ} (ps : List ℝ) (F : List Bool → Level k)
    (a : Level k) : ℝ :=
  expect ps (fun u => if F u = a then 1 else 0)

noncomputable def edgeMass {k : ℕ} (ps : List ℝ) (F : List Bool → Level k)
    (a b : Level k) : ℝ :=
  expect ps (fun u => if F (false :: u) = a ∧ F (true :: u) = b then 1 else 0)

theorem expect_nonneg_zero (ps : List ℝ) (f : List Bool → ℝ)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hf : ∀ u : List Bool, u.length = ps.length → 0 ≤ f u) :
    0 ≤ expect ps f ∧
      (expect ps f = 0 ↔ ∀ u : List Bool, u.length = ps.length → f u = 0) := by
  induction ps generalizing f with
  | nil =>
      simp [expect, hf [] rfl]
  | cons p ps ih =>
      have hp₀ := hp p (by simp)
      have hp₁ : 0 < 1 - p := sub_pos.mpr hp₀.2
      have hps : ∀ q ∈ ps, 0 < q ∧ q < 1 := by
        intro q hq
        exact hp q (by simp [hq])
      have hfalse := ih (fun u => f (false :: u)) hps (by
        intro u hu
        exact hf (false :: u) (by simp [hu]))
      have htrue := ih (fun u => f (true :: u)) hps (by
        intro u hu
        exact hf (true :: u) (by simp [hu]))
      have h₀ := mul_nonneg hp₁.le hfalse.1
      have h₁ := mul_nonneg hp₀.1.le htrue.1
      rw [expect]
      refine ⟨add_nonneg h₀ h₁, ?_⟩
      constructor
      · intro h
        have hz₀ : (1 - p) * expect ps (fun u => f (false :: u)) = 0 := by
          linarith
        have hz₁ : p * expect ps (fun u => f (true :: u)) = 0 := by
          linarith
        have hf₀ := hfalse.2.mp ((mul_eq_zero.mp hz₀).resolve_left hp₁.ne')
        have hf₁ := htrue.2.mp ((mul_eq_zero.mp hz₁).resolve_left hp₀.1.ne')
        intro u hu
        cases u with
        | nil => simp at hu
        | cons b u =>
            have hu' : u.length = ps.length := by simpa using hu
            cases b with
            | false => exact hf₀ u hu'
            | true => exact hf₁ u hu'
      · intro h
        have hz₀ : expect ps (fun u => f (false :: u)) = 0 := by
          apply hfalse.2.mpr
          intro u hu
          exact h (false :: u) (by simp [hu])
        have hz₁ : expect ps (fun u => f (true :: u)) = 0 := by
          apply htrue.2.mpr
          intro u hu
          exact h (true :: u) (by simp [hu])
        rw [hz₀, hz₁, mul_zero, mul_zero, add_zero]

private theorem expect_congr (ps : List ℝ) (f g : List Bool → ℝ)
    (h : ∀ u, f u = g u) :
    expect ps f = expect ps g := by
  exact congrArg (expect ps) (funext h)

private theorem expect_add (ps : List ℝ) (f g : List Bool → ℝ) :
    expect ps (fun u => f u + g u) = expect ps f + expect ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
      simp only [expect]
      rw [ih (fun u => f (false :: u)) (fun u => g (false :: u)),
          ih (fun u => f (true :: u)) (fun u => g (true :: u))]
      ring

private theorem expect_sub (ps : List ℝ) (f g : List Bool → ℝ) :
    expect ps (fun u => f u - g u) = expect ps f - expect ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
      simp only [expect]
      rw [ih (fun u => f (false :: u)) (fun u => g (false :: u)),
          ih (fun u => f (true :: u)) (fun u => g (true :: u))]
      ring

private theorem expect_fin_sum (k : ℕ) (ps : List ℝ)
    (f : Fin k → List Bool → ℝ) :
    expect ps (fun u => ∑ i, f i u) = ∑ i, expect ps (f i) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
      simp only [expect]
      rw [ih (fun i u => f i (false :: u)),
          ih (fun i u => f i (true :: u))]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]

private theorem level_transition (k : ℕ) (a b : Level k)
    (h : Level.rel a b) :
    let I := fun v c : Level k => if v = c then (1 : ℝ) else 0
    let E := fun c d : Level k => if a = c ∧ b = d then (1 : ℝ) else 0
    I b .bottom = I a .bottom -
        (∑ i : Fin k, E .bottom (.branch i)) - E .bottom .top ∧
    I b .top = I a .top +
        (∑ i : Fin k, E (.branch i) .top) + E .bottom .top ∧
    (∀ i : Fin k, I b (.branch i) =
        I a (.branch i) + E .bottom (.branch i) - E (.branch i) .top) := by
  dsimp only
  cases a with
  | bottom =>
      cases b with
      | bottom => simp
      | branch j =>
          simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
      | top => simp
  | branch i =>
      cases b with
      | bottom => simp [Level.rel] at h
      | branch j =>
          have hij : i = j := h
          subst j
          simp
      | top =>
          simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  | top =>
      cases b with
      | bottom => simp [Level.rel] at h
      | branch j => simp [Level.rel] at h
      | top => simp

theorem section_transition_masses (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hF : ∀ u, Level.rel (F (false :: u)) (F (true :: u))) :
    let F0 := fun u => F (false :: u)
    let F1 := fun u => F (true :: u)
    let x := fun i : Fin k => edgeMass ps F .bottom (.branch i)
    let y := fun i : Fin k => edgeMass ps F (.branch i) .top
    let z := edgeMass ps F .bottom .top
    labelMass ps F1 .bottom = labelMass ps F0 .bottom-(∑ i,x i)-z ∧
      labelMass ps F1 .top = labelMass ps F0 .top+(∑ i,y i)+z ∧
      (∀ i, labelMass ps F1 (.branch i) =
        labelMass ps F0 (.branch i)+x i-y i) := by
  dsimp only [labelMass, edgeMass]
  have ht := fun u =>
    level_transition k (F (false :: u)) (F (true :: u)) (hF u)
  refine ⟨?_, ?_, ?_⟩
  · rw [← expect_fin_sum k ps
          (fun i u => if F (false :: u) = .bottom ∧
            F (true :: u) = .branch i then (1 : ℝ) else 0)]
    rw [← expect_sub, ← expect_sub]
    apply expect_congr
    intro u
    exact (ht u).1
  · rw [← expect_fin_sum k ps
          (fun i u => if F (false :: u) = .branch i ∧
            F (true :: u) = .top then (1 : ℝ) else 0)]
    rw [← expect_add, ← expect_add]
    apply expect_congr
    intro u
    exact (ht u).2.1
  · intro i
    rw [← expect_add, ← expect_sub]
    apply expect_congr
    intro u
    exact (ht u).2.2 i

theorem edge_mass_zero (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (a b : Level k) (hp : ∀ p ∈ ps, 0 < p ∧ p < 1) :
    0 ≤ edgeMass ps F a b ∧
      (edgeMass ps F a b = 0 ↔ ∀ u : List Bool, u.length = ps.length →
        ¬ (F (false :: u) = a ∧ F (true :: u) = b)) := by
  unfold edgeMass
  have h := expect_nonneg_zero ps
    (fun u => if F (false :: u) = a ∧ F (true :: u) = b
      then (1 : ℝ) else 0) hp (by
        intro u _
        split
        · exact zero_le_one
        · exact le_rfl)
  refine ⟨h.1, h.2.trans ?_⟩
  constructor
  · intro hz u hu hab
    have he := hz u hu
    simp [hab] at he
  · intro hn u hu
    exact if_neg (hn u hu)

end StrongFKG
