import AstraLive.LensBase

namespace SpectralGeometry.Spin

theorem inverse_lift {p q : ℤ} (h : IsCoprime p (2*q)) :
    Odd p ∧ ∃ r : ℤ, Odd r ∧ 2*q ∣ p*r-1 := by
  obtain ⟨r,b,hb⟩ := h
  have hodd : Odd (p*r) := ⟨-(b*q),by linear_combination hb⟩
  obtain ⟨hp,hr⟩ := Int.odd_mul.mp hodd
  exact ⟨hp,r,hr,-b,by linear_combination hb⟩

private lemma oriented_coprime {q : ℕ} {p : ℤ} (hp : p.natAbs.Coprime (2*q)) :
    IsCoprime p (2*(q:ℤ)) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact hp

private lemma reflect_gen (q u s : ℤ) (z : ℝ) :
    gen q (-u) s z = gen q u (-s) z := by
  have hw (e i : ℤ) : weight q (-u) e i = weight q u (-e) i := by
    rw [weight,weight,show (-u-e)*i = -((u- -e)*i) by ring]
    simp [angle,neg_div]
  have hp (i : ℤ) : pole q (-u*i) = pole q (u*i) := by
    rw [pole,pole,show 2*(-u*i) = -(2*(u*i)) by ring]
    simp [angle,neg_div]
  simp only [gen,hw,hp]

theorem orient
    (solve : ∀ {q r p u : ℤ}, 0 < q → 0 < r → IsCoprime p (2*q) → IsCoprime u (2*r) →
      (∀ s : ℤ, s = 1 ∨ s = -1 → ∀ z : ℝ, 0 < z → z < 1 →
        gen q p s z = gen r u s z) → q = r ∧ (2*q ∣ p-u ∨ 2*q ∣ p*u-1)) :
    let F := fun (q : ℕ) (p s : ℤ) (z : ℝ) =>
      (2 / (q : ℝ)) * ∑ k ∈ Finset.range q,
        let t := Real.pi * (k : ℝ) / (q : ℝ)
        let d := fun a : ℝ => 1 - 2 * z * Real.cos (2 * a * t) + z ^ 2
        (Real.cos (((p - s : ℤ) : ℝ) * t) -
          z * Real.cos (((p + s : ℤ) : ℝ) * t)) / (d 1 * d (p : ℝ))
    ∀ (q r : ℕ) (p u ε : ℤ),
      0 < q → 0 < r →
      p.natAbs.Coprime (2 * q) → u.natAbs.Coprime (2 * r) →
      (ε = 1 ∨ ε = -1) →
      (∀ (s : ℤ), (s = 1 ∨ s = -1) → ∀ z : ℝ, 0 < z → z < 1 →
        F q p s z = F r u (ε * s) z) →
      q = r ∧ ((2 * (q : ℤ)) ∣ p - ε * u ∨ (2 * (q : ℤ)) ∣ p * u - ε) := by
  intro F q r p u ε hq hr hp hu hε hF
  have hgen (d : ℕ) (v s : ℤ) (z : ℝ) : F d v s z = gen d v s z := by
    simp only [F,gen,Int.toNat_natCast,Int.cast_natCast]
    apply congrArg (fun y : ℝ => (2/(d:ℝ))*y)
    apply Finset.sum_congr rfl
    intro k _
    have hangle (b : ℤ) :
        angle d (b*k) = (b:ℝ) * (Real.pi * (k:ℝ) / (d:ℝ)) := by
      unfold angle
      push_cast
      ring
    simp only [weight,pole,sub_neg_eq_add,← mul_assoc (2:ℤ) v, hangle,
      Int.cast_mul,Int.cast_ofNat,mul_one]
  have hcu : IsCoprime (ε*u) (2*(r:ℤ)) := by
    rcases hε with rfl|rfl
    · rw [one_mul]
      exact oriented_coprime hu
    · rw [neg_one_mul]
      exact (oriented_coprime hu).neg_left
  have heq (s : ℤ) (hs : s = 1 ∨ s = -1) (z : ℝ) (hz : 0 < z) (hz' : z < 1) :
      gen q p s z = gen r (ε*u) s z := by
    rw [← hgen, hF s hs z hz hz', hgen]
    rcases hε with rfl|rfl
    · rw [one_mul,one_mul]
    · rw [neg_one_mul,neg_one_mul,reflect_gen]
  obtain ⟨he,hd⟩ := solve (by exact_mod_cast hq) (by exact_mod_cast hr)
    (oriented_coprime hp) hcu heq
  refine ⟨Int.natCast_inj.mp he,hd.imp_right ?_⟩
  intro h
  rcases hε with rfl|rfl
  · rwa [one_mul] at h
  · obtain ⟨b,hb⟩ := h
    exact ⟨-b,by linear_combination -hb⟩

end SpectralGeometry.Spin
