import AstraLive.GrowthFilter

namespace NonnegativeControl
open Polynomial
namespace GrowthSum

private lemma steps_sum (L : List ℂ) (S : Finset ℂ) (F : ℂ → ℕ → ℂ) (ε : ℂ)
    (G : ℕ → ℂ) (i : ℕ) :
    steps L (fun j => (∑ z ∈ S, F z j) - ε * G j) i =
      (∑ z ∈ S, steps L (F z) i) - ε * steps L G i := by
  induction L generalizing F G with
  | nil => simp [steps]
  | cons b L ih =>
    have he : stepSeq b (fun j => (∑ z ∈ S, F z j) - ε * G j) =
        fun j => (∑ z ∈ S, stepSeq b (F z) j) - ε * stepSeq b G j := by
      funext j
      simp only [stepSeq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    simp only [steps, he]
    exact ih (fun z => stepSeq b (F z)) (stepSeq b G)

private lemma kill_exp (L : List ℂ) (r : ℝ) (hr : (r:ℂ) ∈ L) {δ : ℝ} (hd : 0 < δ)
    (σ : ℝ) (i : ℕ) :
    steps (L.map fun z => Complex.exp (δ*z))
      (fun j => (Real.exp (r*((j:ℝ)*δ+σ)) : ℂ)) i = 0 := by
  have hk := filtered_kill L (r:ℂ) δ 1 (by simpa using List.count_pos_iff.mpr hr)
  have hh := filtered_eval L (r:ℂ) hd 1 σ i
  rw [hk] at hh
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul, add_comm σ, eval_one, mul_one, eval_zero,
    mul_zero] using hh

private lemma isolate (S : Finset ℂ) (u : ℂ) (hu : u ∈ S) (F : ℂ → ℂ)
    (h : ∀ z ∈ S, z ≠ u → z.im ≤ u.im → F z = 0) :
    (∑ z ∈ S, F z) = F u + ∑ z ∈ S.filter (fun z => u.im < z.im), F z := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => u.im < z.im), add_comm]
  congr 1
  apply Finset.sum_eq_single u
  · intro z hz hzu
    obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
    exact h z hz hzu (le_of_not_gt hn)
  · simp [hu]

end GrowthSum
open GrowthSum

theorem filtered_sum (S : Finset ℂ) (n : ℕ) (u : ℂ) (hu : u ∈ S)
    (r : ℝ) (L : List ℂ) (hr : (r:ℂ) ∈ L)
    (hk : ∀ z ∈ S, z ≠ u → z.im ≤ u.im → n < L.count z)
    (P : ℂ → Polynomial ℂ) (hP : ∀ z ∈ S, (P z).natDegree ≤ n)
    (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, (f t : ℂ) = ∑ z ∈ S, Complex.exp (z*t) * (P z).eval (t:ℂ))
    (a ε σ δ : ℝ) (hd : 0 < δ) :
    let x := fun i : ℕ => a+((i:ℝ)*δ+σ)
    let Q := fun z => filtered L z δ (P z)
    let y := steps (L.map fun z => Complex.exp (δ*z))
      (fun j => ((f (x j) - ε * Real.exp (r*((j:ℝ)*δ+σ)) : ℝ) : ℂ))
    let g := fun i => (Q u).eval (x i:ℂ) + ∑ z ∈ S.filter (fun z => u.im < z.im),
      Complex.exp ((z-u)*x i) * (Q z).eval (x i:ℂ)
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, rot (Complex.exp (δ*u)) y i = c * g i := by
  intro x Q y g
  let F := fun z : ℂ => fun j => Complex.exp (z*x j) * (P z).eval (x j:ℂ)
  let G := fun j : ℕ => (Real.exp (r*((j:ℝ)*δ+σ)) : ℂ)
  let U := L.map fun z => Complex.exp (δ*z)
  have hx : x = fun i : ℕ => a+σ+(i:ℝ)*δ := by
    funext i
    unfold x
    ring
  have hsteps (z : ℂ) (i : ℕ) :
      steps U (F z) i = (δ:ℂ)^L.length * Complex.exp (z*x i) * (Q z).eval (x i:ℂ) := by
    unfold F
    rw [hx]
    exact filtered_eval L z hd (P z) (a+σ) i
  have hy (i : ℕ) : y i = (δ:ℂ)^L.length * Complex.exp (u*x i) * g i := by
    have he : y i = (∑ z ∈ S, steps U (F z) i) - ε * steps U G i := by
      unfold y
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, hf]
      exact steps_sum U S F ε G i
    rw [he, show steps U G i = 0 from kill_exp L r hr hd σ i, mul_zero, sub_zero]
    have hz : ∀ z ∈ S, z ≠ u → z.im ≤ u.im → steps U (F z) i = 0 := by
      intro z hz hne hle
      have hQ : Q z = 0 := filtered_kill L z δ (P z) ((hP z hz).trans_lt (hk z hz hne hle))
      rw [hsteps, hQ, eval_zero, mul_zero]
    rw [isolate S u hu (fun z => steps U (F z) i) hz, hsteps]
    unfold g
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hsteps, sub_mul, Complex.exp_sub]
    field_simp [Complex.exp_ne_zero]
  refine ⟨(δ:ℂ)^L.length * Complex.exp (u*((a+σ:ℝ):ℂ)),
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd.ne')) (Complex.exp_ne_zero _), ?_⟩
  intro i
  have he : Complex.exp (u*x i) =
      Complex.exp (u*((a+σ:ℝ):ℂ)) * Complex.exp (δ*u)^i := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hx]
    congr 1
    push_cast
    ring
  rw [rot, hy, he]
  field_simp [Complex.exp_ne_zero]

end NonnegativeControl
