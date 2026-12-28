import AstraLive.Labels
import AstraLive.Recover
import AstraLive.Channels
import AstraLive.PoleData
import AstraLive.Extract
import AstraLive.Orient

namespace SpectralGeometry.Spin

private lemma as_pair {p r q : ℤ} (hp : Odd p) (hr : Odd r) (hi : 2*q ∣ p*r-1) :
    inversePair q ((p-1)/2) ((r-1)/2) := by
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,rfl⟩ := hr
  obtain ⟨j,hj⟩ := hi
  rw [show (2*x+1-1)/2 = x by omega, show (2*y+1-1)/2 = y by omega]
  exact ⟨j, by apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide); linear_combination hj⟩

private theorem solve {q Q p u : ℤ} (hq : 0 < q) (hQ : 0 < Q)
    (hp' : IsCoprime p (2*q)) (hu' : IsCoprime u (2*Q))
    (h : ∀ s : ℤ, s = 1 ∨ s = -1 → ∀ z : ℝ, 0 < z → z < 1 → gen q p s z = gen Q u s z) :
    q = Q ∧ (2*q ∣ p-u ∨ 2*q ∣ p*u-1) := by
  obtain ⟨hp,r,hr,hi⟩ := inverse_lift hp'
  obtain ⟨hu,v,hv,hj⟩ := inverse_lift hu'
  have he := orders_equal hq hQ hp hu h
  subst Q
  obtain ⟨hd,hf⟩ := extract_data hq hp hr hu hv hi hj h
  have hch (s : ℤ) (hs : s = 1 ∨ s = -1) :
      channel q ((p-s)/2) ((r-s)/2) ((u-s)/2) ((v-s)/2) := by
    have hz := double_gcd hq hp hu hs (hd s hs)
    exact sine_channel hq (inv_gcd hq hp hr hi hs) hz (hz.trans (inv_gcd hq hu hv hj hs))
      (residue_data hq hp hr hu hv hi hj hs hd hf) recover
  have step (x : ℤ) : (x- -1)/2 = (x-1)/2+1 := by omega
  have hm := hch (-1) (.inr rfl)
  simp only [step] at hm
  have hresult := spinLabelRigidity q _ _ _ _ hq (as_pair hp hr hi) (as_pair hu hv hj)
    (hch 1 (.inl rfl)) hm
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hu
  rw [show 2*((p-1)/2)+1 = p by omega,show 2*((u-1)/2)+1 = u by omega] at hresult
  exact ⟨rfl,hresult⟩

end SpectralGeometry.Spin

theorem SpectralGeometry.spinLensRigidity :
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
  exact SpectralGeometry.Spin.orient SpectralGeometry.Spin.solve
