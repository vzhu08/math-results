import AstraLive.Lacunary

namespace FibSums.Lacunary

open Finset
noncomputable section

structure Scale (q : ℝ) where
  growth : 1 < q
  d : ℝ
  small : 0 < d
  plus : 1+d < q
  minus : 1 < (1-d)*q
  K : ℕ
  gap : 0 < K
  far : 1 ≤ d*q^K
  c : ℝ
  pos : 0 < c
  margin : (1-c)*q = 1+d
  L : ℕ
  width : 2 < c*q^L

variable {q : ℝ} {u : ℕ → ℝ}

theorem choose_scale (hq : 1 < q) : Nonempty (Scale q) := by
  have hp : 0 < q := by linarith
  let d := (q-1)/(2*q)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  have eq : d*(2*q) = q-1 := div_mul_cancel₀ _ (by positivity)
  have h₁ : 1+d < q := by nlinarith
  have h₂ : 1 < (1-d)*q := by nlinarith
  let c := (q-1-d)/q
  have hc : 0 < c := div_pos (by linarith) hp
  have e : (1-c)*q = 1+d := by
    have : c*q = q-1-d := div_mul_cancel₀ _ hp.ne'
    linarith
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/d) hq
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (2/c) hq
  have hk : 1 < d*q^K := by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hK
  have kp : 0 < K := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero,mul_one] at hk
    nlinarith
  exact ⟨⟨hq,d,hd,h₁,h₂,K,kp,hk.le,c,hc,e,L,by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hL⟩⟩

theorem monotone (p : Scale q) (h : Growth u q) : StrictMono u := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact (lt_mul_of_one_lt_left (h i).1 p.growth).trans_le (h i).2

theorem grow (p : Scale q) (h : Growth u q) (i k : ℕ) : q^k*u i ≤ u (i+k) := by
  have hq : 0 ≤ q := by linarith [p.growth]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih hq).trans (h _).2

theorem single (p : Scale q) (h : Growth u q) {i j : ℕ} (hij : i < j) :
    q * u i ≤ u j := (h i).2.trans ((monotone p h).monotone hij)

theorem separate (p : Scale q) (h : Growth u q) {i j : ℕ} (hij : i+p.K ≤ j) :
    u i ≤ p.d * u j := by
  calc
    _ ≤ p.d*q^p.K*u i := le_mul_of_one_le_left (h i).1.le p.far
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((grow p h _ _).trans ((monotone p h).monotone hij))
        p.small.le

theorem window (p : Scale q) (h : Growth u q) (v : ℝ) (J : Finset ℕ)
    (hw : ∀ j ∈ J, p.c * u j ≤ v ∧ v ≤ 2*u j) : J.card ≤ p.L := by
  rcases J.eq_empty_or_nonempty with rfl|hJ
  · simp
  let i := J.min' hJ
  have hi : i ∈ J := min'_mem _ _
  suffices J ⊆ Ico i (i+p.L) by simpa using card_le_card this
  intro j hj
  refine mem_Ico.mpr ⟨min'_le _ _ hj,?_⟩
  by_contra! he
  have hl := (grow p h i p.L).trans ((monotone p h).monotone he)
  have a := mul_le_mul_of_nonneg_left hl p.pos.le
  have b := mul_lt_mul_of_pos_right p.width (h i).1
  rw [mul_assoc] at b
  exact b.not_ge (a.trans ((hw j hj).1.trans (hw i hi).2))

end
end FibSums.Lacunary
