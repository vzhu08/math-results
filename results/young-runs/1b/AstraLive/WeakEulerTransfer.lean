import AstraLive.WeakLogAlgebra
import AstraLive.Solution

noncomputable section
namespace YoungRuns

open Filter Set Polynomial LogObstruction
open scoped Topology

/-- Action by the polynomial in the real Euler derivative on a positive germ. -/
def actEuler (p : Polynomial ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ p.support, p.coeff k * (realEuler^[k] f) x

def actTheta (p : Polynomial ℂ) (Q : ℕ → Polynomial ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ p.support, C (p.coeff k) * (thetaPoly^[k] Q) n

def logCoeffs (Q : ℕ → Polynomial ℂ) (n j : ℕ) := (Q n).coeff j

theorem iterated_theta_coeff (Q : ℕ → Polynomial ℂ) (k n j : ℕ) :
    ((thetaPoly^[k] Q) n).coeff j = (theta^[k] (logCoeffs Q)) n j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', thetaPoly, theta,
      coeff_add, coeff_C_mul, coeff_derivative, ih, ih, Nat.cast_succ, mul_comm _ (j + 1 : ℂ)]

theorem WeakLogExpansion.act {f : ℝ → ℂ} {Q : ℕ → Polynomial ℂ}
    (h : WeakLogExpansion f Q) (p : Polynomial ℂ) :
    WeakLogExpansion (actEuler p f) (actTheta p Q) :=
  WeakLogExpansion.sum p.support fun k _ => (h.iterate k).scale (p.coeff k)

/-- An equation on a positive interval, with a finite number of shifts. -/
def LocalEulerEquation (P : ℕ → Polynomial ℂ) (f : ℝ → ℂ) : Prop :=
  ∃ r : ℕ, (∀ i > r, P i = 0) ∧
    ∀ᶠ (x : ℝ) in 𝓝[>] (0 : ℝ), ∑ i ∈ Finset.range (r+1), (x : ℂ)^i * actEuler (P i) f x = 0

theorem formal_of_weak_euler {f : ℝ → ℂ} {P Q : ℕ → Polynomial ℂ}
    (h : WeakLogExpansion f Q) (eq : LocalEulerEquation P f) :
    Annihilates P (logCoeffs Q) := by
  obtain ⟨r, hr, he⟩ := eq
  have hw := WeakLogExpansion.sum (Finset.range (r+1)) fun i _ => (h.act (P i)).shift i
  have hz := hw.unique WeakLogExpansion.zero he
  intro n j
  have hc := congrArg (fun A : ℕ → Polynomial ℂ => (A n).coeff j) hz
  simp only [finsetSum_coeff, coeff_zero] at hc
  let u := fun i => (logShift i (actTheta (P i) Q) n).coeff j
  have hu : ∑ i ∈ Finset.range (r+1), u i = 0 := hc
  have hn : ∑ i ∈ Finset.range (n+1), u i = 0 := by
    rcases le_total n r with hnr | hrn
    · rw [← hu]
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnr))
      intro i _ hi
      simp only [Finset.mem_range] at hi
      simp [u, logShift, show ¬ i ≤ n by omega]
    · rw [← hu]
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrn))
      intro i _ hi
      simp only [Finset.mem_range] at hi
      simp [u, logShift, actTheta, hr i (by omega)]
  rw [← hn]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [u, logShift, ite_eq_left hin, actTheta, finsetSum_coeff, coeff_C_mul,
    iterated_theta_coeff]

/-- Transfer all log coefficients at once. Only the undifferentiated
asymptotics and smoothness at strictly positive arguments are required. -/
theorem formal_of_local_euler {f : ℝ → ℂ} {P Q : ℕ → Polynomial ℂ}
    (hs : SmoothRight f) (h : HasLogExpansion f Q) (eq : LocalEulerEquation P f) :
    Annihilates P (logCoeffs Q) :=
  formal_of_weak_euler (h.weak hs) eq

theorem Annihilates_remove_prefix {P : ℕ → Polynomial ℂ} {u : ℕ → ℕ → ℂ}
    (h : Annihilates P u) {m : ℕ} (h0 : ∀ i < m, P i = 0) :
    Annihilates (fun i => P (m+i)) u := by
  intro n j
  have eq := h (m+n) j
  rw [Nat.add_assoc, Finset.sum_range_add] at eq
  have hz : (∑ i ∈ Finset.range m, ∑ k ∈ (P i).support,
      (P i).coeff k * (theta^[k] u) (m+n-i) j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [h0 i (Finset.mem_range.mp hi)]
  simpa only [hz, zero_add, Nat.add_sub_add_left] using eq

/-- Applies to either restricted-run problem, given the expansion data
of the original obstruction and the scalar asymptotic realization. -/
theorem no_local_euler {V : Type} [AddCommGroup V] [Module ℂ V] (D : Expansion ℂ V)
    {f : ℝ → ℂ} {Q : ℕ → Polynomial ℂ}
    (hs : SmoothRight f) (h : HasLogExpansion f Q) (hq : logCoeffs Q = scalar D)
    {P : ℕ → Polynomial ℂ} (hne : ∃ i, P i ≠ 0) (eq : LocalEulerEquation P f) :
    False := by
  classical
  have hd := formal_of_local_euler hs h eq
  rw [hq] at hd
  let m := Nat.find hne
  have low : ∀ i < m, P i = 0 := fun i hi => not_not.mp (Nat.find_min hne hi)
  apply no_euler_equation D
  exact ⟨fun i => P (m+i), by simpa using Nat.find_spec hne, Annihilates_remove_prefix hd low⟩

end YoungRuns
