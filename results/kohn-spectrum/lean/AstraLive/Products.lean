import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Complex.Basic

namespace Kohn

theorem swap_sum (f : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ a ∈ n.divisors, f a (n/a)) = ∑ a ∈ n.divisors, f (n/a) a :=
  (Nat.sum_divisorsAntidiagonal f).symm.trans (Nat.sum_divisorsAntidiagonal' f)

theorem split_power (f : ℕ → ℕ → ℂ) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : ¬ p ∣ n) (t : ℕ) :
    (∑ a ∈ (n*p^t).divisors, f a (n*p^t/a)) =
      ∑ i ∈ Finset.range (t+1), ∑ a ∈ n.divisors, f (a*p^i) (n/a*p^(t-i)) := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    have hpos := Nat.mul_pos hn (pow_pos hp.pos (t+1))
    have hfilter : ((n*p^(t+1)).divisors.filter (fun a => ¬ p ∣ a)) = n.divisors := by
      ext a
      rw [Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨ha, -⟩, hpa⟩
        exact ⟨((hp.coprime_iff_not_dvd.mpr hpa).symm.pow_right _).dvd_of_dvd_mul_right ha,
          hn.ne'⟩
      · rintro ⟨ha, -⟩
        exact ⟨⟨dvd_mul_of_dvd_left ha _, hpos.ne'⟩, fun hpa => h (dvd_trans hpa ha)⟩
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => p ∣ a), hfilter,
      Finset.sum_range_succ']
    apply congrArg₂ (· + ·)
    · simp only [Nat.add_sub_add_right, pow_succ, ← Nat.mul_assoc]
      rw [← ih (fun a b => f (a*p) b)]
      symm
      refine Finset.sum_bij (fun a _ => a*p) ?_ ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors ha) p,
            (Nat.mul_pos (Nat.mul_pos hn (pow_pos hp.pos t)) hp.pos).ne'⟩,
          dvd_mul_left p a⟩
      · exact fun _ _ _ _ hab => Nat.mul_right_cancel hp.pos hab
      · intro b hb
        obtain ⟨hb, hpb⟩ := Finset.mem_filter.mp hb
        obtain ⟨a, rfl⟩ := hpb
        rw [Nat.mul_comm p a] at hb ⊢
        exact ⟨a, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_right hp.pos).mp
          (Nat.dvd_of_mem_divisors hb), (Nat.mul_pos hn (pow_pos hp.pos t)).ne'⟩, rfl⟩
      · intro a _
        rw [Nat.mul_div_mul_right _ _ hp.pos]
    · refine Finset.sum_congr rfl ?_
      intro a ha
      rw [pow_zero, Nat.mul_one, Nat.sub_zero, Nat.mul_comm n, Nat.mul_div_assoc _
        (Nat.dvd_of_mem_divisors ha), Nat.mul_comm]

theorem split_prime (f : ℕ → ℕ → ℂ) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : ¬ p ∣ n) :
    (∑ a ∈ (n*p).divisors, f a (n*p/a)) =
      ∑ a ∈ n.divisors, (f (a*p) (n/a) + f a (n/a*p)) := by
  simpa [Finset.sum_range_succ', Finset.sum_add_distrib] using split_power f hn hp h 1

end Kohn
