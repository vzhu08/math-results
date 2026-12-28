import AstraLive.Skew
import AstraLive.Layers
import AstraLive.Obstruction

open Kohn

theorem SpectralGeometry.kohnBidegreeRecovery :
    ∀ (k m c : ℕ), 0 < k → 0 < c →
    ∀ (A B C : Fin m → ℂ) (R S : Fin m → ℕ),
      (∀ i, A i ^ k = 1 ∧ B i ^ k = 1 ∧ orderOf (A i) = orderOf (B i)) →
      let term := fun (i : Fin m) (a b : ℕ) =>
        C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b
      let f := fun a b : ℕ => ∑ i : Fin m, term i a b
      let D := fun p q : ℕ => f (p + c) q
      let L := fun r : ℕ => D r 0
      let obstruction := 2 * c * (∏ p ∈ (2 * c).primeFactors, p)
      (∀ p q : ℕ, D p q = D q p) →
      (∀ a b : ℕ, 0 < a → a < c → f a b = 0) →
      ((∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, f a (n / a)) = 0) ↔
        ((∀ p q : ℕ, D p q =
          if c ∣ p ∧ c ∣ q ∧ (2 * c) ∣ (p + q)
          then (-1 : ℂ) ^ (q / c) * L (p + q) else 0) ∧
        (∀ N : ℕ, ¬ (obstruction ∣ N) → ∀ a b : ℕ,
          (∑ i ∈ Finset.univ.filter (fun i => orderOf (A i) = N), term i a b) = 0))) := by
  intro k m c hk hc A B C R S he term f D L obstruction hs hz
  constructor
  · intro h
    have hsk : ∀ a b, f a b = - f b a := skew_of_divisors hk A B C R S he h
    refine ⟨pattern hc hs hz hsk,?_⟩
    intro N hbad
    let T := Finset.univ.filter fun i => orderOf (A i) = N
    by_cases hh : N = 0
    · intro a b
      refine Finset.sum_eq_zero fun i hi => ?_
      have hn := (Finset.mem_filter.mp hi).2
      exact ((orderOf_eq_zero_iff'.mp (hn.trans hh)) k hk (he i).1).elim
    let g := fun a b => ∑ i ∈ T, term i a b
    have hr := project_layer hk hc A B C R S he hs hz hsk N
    have hz' : ∀ a b, 0 < a → a < c → g a b = 0 := by
      simpa only [g,T,Finset.sum_filter] using hr.1
    have hsk' : ∀ a b, g a b = - g b a := by
      simpa only [g,T,Finset.sum_filter] using hr.2.1
    have hp : Pattern g c := by
      simpa only [g,T,Finset.sum_filter] using hr.2.2
    apply layer_zero hc hz' hsk' hp
    let P : ↥T → Polynomial ℂ := fun i =>
      Polynomial.C (C i * (0:ℂ)^S i) * Polynomial.X^R i
    have conv (a : ℕ) :
        g a 0 = ∑ i : ↥T, (P i).eval (a:ℂ) * A i ^ a := by
      unfold g
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [P,term,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
        Polynomial.eval_X,Nat.cast_zero,pow_zero,mul_one]
      ring
    intro a
    rw [conv]
    refine residue_block (Nat.mul_pos (by decide) hc) (Nat.pos_of_ne_zero hh) hbad
      (fun i : ↥T => A i) P (fun i => (Finset.mem_filter.mp i.property).2) c ?_ a
    intro x hx
    rw [← conv]
    exact residue_vanish hc hz' hsk' hp x hx
  · rintro ⟨hp,_⟩
    exact divisor_of_skew (skew_pos hc hz hp)
