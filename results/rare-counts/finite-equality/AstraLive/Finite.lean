import AstraLive.Gap
import AstraLive.Transitions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace StrongFKG

def MonotoneLevel {k : ℕ} (F : List Bool → Level k) : Prop :=
  ∀ u v, List.Forall₂ (· ≤ ·) u v → Level.rel (F u) (F v)

noncomputable def totalGap {k : ℕ} (ps : List ℝ) (F : List Bool → Level k) : ℝ :=
  gap (labelMass ps F .bottom) (labelMass ps F .top)
    (fun i => labelMass ps F (.branch i))

private theorem monotone_section {k : ℕ} {F : List Bool → Level k}
    (hF : MonotoneLevel F) (b : Bool) :
    MonotoneLevel (fun u => F (b :: u)) := by
  intro u v huv
  exact hF (b :: u) (b :: v) (List.Forall₂.cons le_rfl huv)

private theorem monotone_head {k : ℕ} {F : List Bool → Level k}
    (hF : MonotoneLevel F) :
    ∀ u, Level.rel (F (false :: u)) (F (true :: u)) := by
  intro u
  have hu : List.Forall₂ (· ≤ ·) u u := by
    induction u with
    | nil => exact List.Forall₂.nil
    | cons b u ih => exact List.Forall₂.cons le_rfl ih
  exact hF (false :: u) (true :: u)
    (List.Forall₂.cons (by decide : false ≤ true) hu)

private theorem labelMass_cons {k : ℕ} (p : ℝ) (ps : List ℝ)
    (F : List Bool → Level k) (a : Level k) :
    labelMass (p :: ps) F a =
      (1-p) * labelMass ps (fun u => F (false :: u)) a +
        p * labelMass ps (fun u => F (true :: u)) a := by
  rfl

private theorem totalGap_section (k : ℕ) (p : ℝ) (ps : List ℝ)
    (F : List Bool → Level k) (hp : 0 < p) (hp' : p < 1)
    (hps : ∀ q ∈ ps, 0 < q ∧ q < 1) (hF : MonotoneLevel F)
    (h0 : 0 ≤ totalGap ps (fun u => F (false :: u)))
    (h1 : 0 ≤ totalGap ps (fun u => F (true :: u))) :
    let F0 := fun u => F (false :: u)
    let F1 := fun u => F (true :: u)
    let x := fun i : Fin k => edgeMass ps F .bottom (.branch i)
    let y := fun i : Fin k => edgeMass ps F (.branch i) .top
    let z := edgeMass ps F .bottom .top
    0 ≤ totalGap (p :: ps) F ∧
      (totalGap (p :: ps) F = 0 ↔
        totalGap ps F0 = 0 ∧ totalGap ps F1 = 0 ∧ z = 0 ∧
        (∀ i, x i * y i = 0) ∧
        (∀ i j, i ≠ j → x i * x j = 0) ∧
        (∀ i j, i ≠ j → y i * y j = 0)) := by
  dsimp only
  obtain ⟨hd, hu, hs⟩ :=
    section_transition_masses k ps F (monotone_head hF)
  have hz := (edge_mass_zero k ps F .bottom .top hps).1
  have hx : ∀ i : Fin k, 0 ≤ edgeMass ps F .bottom (.branch i) :=
    fun i => (edge_mass_zero k ps F .bottom (.branch i) hps).1
  have hy : ∀ i : Fin k, 0 ≤ edgeMass ps F (.branch i) .top :=
    fun i => (edge_mass_zero k ps F (.branch i) .top hps).1
  unfold totalGap at h0 h1 ⊢
  simp only [hd, hu, hs] at h1
  simp only [labelMass_cons, hd, hu, hs]
  exact gap_section_equality k p
    (labelMass ps (fun u => F (false :: u)) .bottom)
    (labelMass ps (fun u => F (false :: u)) .top)
    (edgeMass ps F .bottom .top)
    (fun i => labelMass ps (fun u => F (false :: u)) (.branch i))
    (fun i => edgeMass ps F .bottom (.branch i))
    (fun i => edgeMass ps F (.branch i) .top)
    hp hp' hz hx hy h0 h1

theorem strong_fkg_finite (k : ℕ) (ps : List ℝ) (F : List Bool → Level k)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1) (hF : MonotoneLevel F) :
    0 ≤ totalGap ps F := by
  induction ps generalizing F with
  | nil =>
      have hs : ∀ i : Fin k, 0 ≤ labelMass [] F (.branch i) := by
        intro i
        simp only [labelMass, expect]
        split
        · exact zero_le_one
        · exact le_rfl
      have hpair :
          distinctPairMass (fun i => labelMass [] F (.branch i)) = 0 := by
        apply (distinct_pair_mass_zero k
          (fun i => labelMass [] F (.branch i)) hs).2.mpr
        intro i j hij
        simp only [labelMass, expect]
        by_cases hi : F [] = .branch i
        · have hj : F [] ≠ .branch j := by
            intro hj
            exact hij (Level.branch.inj (hi.symm.trans hj))
          rw [if_neg hj, mul_zero]
        · rw [if_neg hi, zero_mul]
      unfold totalGap gap
      rw [hpair, sub_zero]
      cases h : F [] with
      | bottom => simp [labelMass, expect, h]
      | branch i => simp [labelMass, expect, h]
      | top => simp [labelMass, expect, h]
  | cons p ps ih =>
      have hp₀ := hp p (by simp)
      have hps : ∀ q ∈ ps, 0 < q ∧ q < 1 := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      have h0 := ih (fun u => F (false :: u)) hps
        (monotone_section hF false)
      have h1 := ih (fun u => F (true :: u)) hps
        (monotone_section hF true)
      exact (totalGap_section k p ps F hp₀.1 hp₀.2 hps hF h0 h1).1

theorem strong_fkg_head_equality (k : ℕ) (p : ℝ) (ps : List ℝ)
    (F : List Bool → Level k) (hp : 0 < p) (hp' : p < 1)
    (hps : ∀ q ∈ ps, 0 < q ∧ q < 1) (hF : MonotoneLevel F) :
    let F0 := fun u => F (false :: u)
    let F1 := fun u => F (true :: u)
    let x := fun i : Fin k => edgeMass ps F .bottom (.branch i)
    let y := fun i : Fin k => edgeMass ps F (.branch i) .top
    let z := edgeMass ps F .bottom .top
    totalGap (p :: ps) F = 0 ↔
      totalGap ps F0 = 0 ∧ totalGap ps F1 = 0 ∧ z = 0 ∧
      (∀ i, x i * y i = 0) ∧
      (∀ i j, i ≠ j → x i * x j = 0) ∧
      (∀ i j, i ≠ j → y i * y j = 0) := by
  have h0 := strong_fkg_finite k ps (fun u => F (false :: u))
    hps (monotone_section hF false)
  have h1 := strong_fkg_finite k ps (fun u => F (true :: u))
    hps (monotone_section hF true)
  exact (totalGap_section k p ps F hp hp' hps hF h0 h1).2

end StrongFKG
