import AstraLive.Divisor
import AstraLive.Phase
import AstraLive.Waves
import AstraLive.Expand
import AstraLive.Visible
import AstraLive.MassFormula
import Mathlib.RingTheory.RootsOfUnity.Complex

open Kohn

theorem SpectralGeometry.kohnLensRigidity :
    let H := fun (k t a b : ℕ) =>
      ((Finset.range (a + b)).filter fun j =>
        Nat.ModEq k (j + t * (a - 1)) (t * j + b)).card
    let M := fun (k t n : ℕ) =>
      ∑ a ∈ n.divisors, H k t a (n / a)
    ∀ (k l t u : ℕ), 0 < k → 0 < l → k.Coprime t → l.Coprime u →
      (∀ n : ℕ, 0 < n → M k t n = M l u n) →
      k = l ∧ (Nat.ModEq k t u ∨ Nat.ModEq k (t * u) 1) := by
  intro H M k l t u hk hl ht hu h
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z k := ⟨_, Complex.isPrimitiveRoot_exp k hk.ne'⟩
  obtain ⟨w,hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w l := ⟨_, Complex.isPrimitiveRoot_exp l hl.ne'⟩
  have sum_eq {d : ℕ} (hd : 0 < d) {r : ℂ} (hr : IsPrimitiveRoot r d)
      (s n : ℕ) : (∑ a ∈ n.divisors, wave d s r a (n/a)) = (M d s n : ℂ) := by
    dsimp [M]
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun a ha => (lens_phase hd r hr s a _ (Nat.pos_of_mem_divisors ha)).symm
  have balance (n : ℕ) (hn : 0 < n) :
      (∑ a ∈ n.divisors, wave k t z a (n/a)) = ∑ a ∈ n.divisors, wave l u w a (n/a) := by
    rw [sum_eq hk hz, sum_eq hl hw, h n hn]
  let f := fun a b => wave k t z a b + wave k t z b a + (-1 : ℂ) *
    (wave l u w a b + wave l u w b a)
  let m := fun q x y => mass k t z q x y + (-1 : ℂ) * mass l u w q x y
  have hm : Modes (k*l) f m := (wave_modes hk (dvd_mul_right _ _) ht hz).add
    ((wave_modes hl (dvd_mul_left _ _) hu hw).scale (-1))
  have hd (n : ℕ) (hn : 0 < n) : (∑ a ∈ n.divisors, f a (n/a)) = 0 := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← swap_sum (wave k t z) n, ← swap_sum (wave l u w) n, balance n hn]
    ring
  have hs (a b : ℕ) : f a b = f b a := by unfold f; ring
  have hm' (q : Bool) (x y : ℂ) (hx : x^(k*l) = 1) (hy : y^(k*l) = 1) :
      mass k t z q x y = mass l u w q x y := by
    have eq : m q x y = 0 := by
      apply expand (Nat.mul_pos hk hl) hm _ q x y hx hy
      intro ι _ A B C R S he hf
      simp_rw [hf] at hs hd ⊢
      exact invert _ (Nat.mul_pos hk hl) A B C R S he hs hd
    simpa only [m,neg_one_mul,← sub_eq_add_neg,sub_eq_zero] using eq
  have eq := hm' true 1 1 (one_pow _) (one_pow _)
  rw [mass_formula hk hz _ _ (one_pow _) (one_pow _),
      mass_formula hl hw _ _ (one_pow _) (one_pow _)] at eq
  have hkl : k = l := by
    simp [wt] at eq
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp at eq
    exact_mod_cast eq.symm
  subst l
  refine ⟨rfl, visible hk hz ?_⟩
  intro q x y hx hy
  rw [← mass_formula hk hz t q hx hy, ← mass_formula hk hw u q hx hy]
  exact hm' q x y (by rw [pow_mul,hx,one_pow]) (by rw [pow_mul,hy,one_pow])
