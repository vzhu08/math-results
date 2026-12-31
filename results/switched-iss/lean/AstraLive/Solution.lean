import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace AstraLive

theorem splitRun (ok : ℕ → Prop) (k : ℕ) :
    ∃ i m j : ℕ, k = i+m+j ∧
    (i = 0 ∨ ∃ u : ℕ, i = u+1 ∧ ok u ∧ ¬ ok i) ∧
    (∀ u, u < m → ¬ ok (i+u)) ∧
    ((j = 0 ∧ ¬ ok k) ∨ (∀ u, u ≤ j → ok (i+m+u))) := by
  induction k with
  | zero =>
      refine ⟨0, 0, 0, rfl, Or.inl rfl, ?_, ?_⟩
      · exact fun u hu => (Nat.not_lt_zero u hu).elim
      · by_cases h : ok 0
        · right
          intro u hu
          rw [show 0 + 0 + u = 0 by omega]
          exact h
        · exact Or.inl ⟨rfl, h⟩
  | succ k ih =>
      obtain ⟨i, m, j, he, hi, hf, hend⟩ := ih
      rcases hend with ⟨hj, hk⟩ | hs
      · -- The previous failure joins the prefix of failures.
        refine ⟨i, m + 1, 0, by omega, hi, ?_, ?_⟩
        · intro u hu
          by_cases hum : u < m
          · exact hf u hum
          · rw [show i + u = k by omega]
            exact hk
        · by_cases h : ok (k + 1)
          · right
            intro u hu
            rw [show i + (m + 1) + u = k + 1 by omega]
            exact h
          · exact Or.inl ⟨rfl, h⟩
      · by_cases h : ok (k + 1)
        · refine ⟨i, m, j + 1, by omega, hi, hf, Or.inr ?_⟩
          intro u hu
          by_cases huj : u ≤ j
          · exact hs u huj
          · rw [show i + m + u = k + 1 by omega]
            exact h
        · -- A failure immediately following a success starts a new run.
          have hk : ok k := by
            rw [he]
            exact hs j (le_refl j)
          refine ⟨k + 1, 0, 0, rfl, Or.inr ⟨k, rfl, hk, h⟩, ?_, Or.inl ⟨rfl, h⟩⟩
          exact fun u hu => (Nat.not_lt_zero u hu).elim

end AstraLive

namespace AstraLive

theorem grow {M : ℝ} {X : ℕ → ℝ} (hM : 0 ≤ M)
    (hstep : ∀ k, X (k+1) ≤ M * X k) (i j : ℕ) :
    X (i+j) ≤ M^j * X i := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      X (i+(j+1)) = X (i+j+1) := by rw [Nat.add_assoc]
      _ ≤ M * X (i+j) := hstep _
      _ ≤ M * (M^j * X i) := mul_le_mul_of_nonneg_left ih hM
      _ = M^(j+1) * X i := by rw [pow_succ]; ring

theorem delay {M : ℝ} {X : ℕ → ℝ} {ok : ℕ → Prop}
    (hM : 2 ≤ M) (hX : ∀ k, 0 ≤ X k)
    (hstep : ∀ k, X (k+1) ≤ M * X k)
    (i m : ℕ) (hpast : ∀ u, u < m → ¬ ok (i+u))
    (hfail : ∀ d : ℕ, (∀ u, u < d+2 → ¬ ok (i+u)) →
      M^(2*d) ≤ X (i+d+1)) :
    M^m ≤ M^3 * (1+X i) := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hi := hX i
  by_cases hm : m < 2
  · calc
      M^m ≤ M^3 := pow_le_pow_right₀ hM1 (by omega)
      _ ≤ M^3 * (1+X i) := le_mul_of_one_le_right (by positivity) (by linarith)
  obtain ⟨d, hd⟩ : ∃ d, m = d+2 := ⟨m-2, by omega⟩
  subst m
  have ht : M^d * M^d ≤ M^d * (M * X i) := by
    calc
      M^d * M^d = M^(2*d) := by rw [two_mul, pow_add]
      _ ≤ X (i+d+1) := hfail d hpast
      _ ≤ M^(d+1) * X i := by
        rw [Nat.add_assoc]
        exact grow hM0.le hstep i (d+1)
      _ = M^d * (M * X i) := by rw [pow_succ, mul_assoc]
  have hd := le_of_mul_le_mul_left ht (pow_pos hM0 d)
  calc
    M^(d+2) = M^d * M^2 := pow_add _ _ _
    _ ≤ M * X i * M^2 := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = M^3 * X i := by ring
    _ ≤ M^3 * (1+X i) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem envelopes {M K ρ W C : ℝ} {X Z : ℕ → ℝ} {i m j : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hρ : 0 < ρ)
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hX : ∀ k, 0 ≤ X k)
    (hstep : ∀ k, X (k+1) ≤ M * X k) (hobs : ∀ k, Z k ≤ M * X k)
    (htime : M^m ≤ M^3*(1+X i))
    (hlast : j = 0 ∨ Z (i+m+j) ≤ C*W + K * ρ^j * (M^m)^2) :
    let z := max (Z (i+m+j) - C*W) 0
    let Y := M^3*(1+X i)
    z ≤ M^(j+1)*Y*X i ∧ z ≤ K*ρ^j*Y^2 := by
  have hM0 : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hK0 : 0 < K := by linarith
  have hi := hX i
  let Y := M^3 * (1+X i)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hfirst : max (Z (i+m+j) - C*W) 0 ≤ M^(j+1)*Y*X i := by
    refine max_le ?_ (by positivity)
    calc
      Z (i+m+j)-C*W ≤ Z (i+m+j) := sub_le_self _ (by positivity)
      _ ≤ M * X (i+m+j) := hobs _
      _ ≤ M * (M^(m+j) * X i) := by
        rw [Nat.add_assoc]
        exact mul_le_mul_of_nonneg_left (grow hM0.le hstep i (m+j)) hM0.le
      _ = M^(j+1) * M^m * X i := by rw [pow_add, pow_succ]; ring
      _ ≤ M^(j+1) * Y * X i := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htime (by positivity)) hi
  refine ⟨hfirst, ?_⟩
  rcases hlast with hj | hgood
  · subst j
    have hmy : M * X i ≤ Y := by
      unfold Y
      calc
        M * X i ≤ M^3 * X i := mul_le_mul_of_nonneg_right
          (by simpa only [pow_one] using
            (pow_le_pow_right₀ hM1 (show 1 ≤ (3:ℕ) by decide))) hi
        _ ≤ M^3*(1+X i) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine hfirst.trans ?_
    calc
      M^(0+1) * Y * X i = Y * (M * X i) := by rw [Nat.zero_add, pow_one]; ring
      _ ≤ Y * Y := mul_le_mul_of_nonneg_left hmy hY
      _ = Y^2 := (pow_two _).symm
      _ ≤ K*ρ^0*Y^2 := le_mul_of_one_le_left (by positivity) (by simpa using hK)
  · refine max_le ?_ (by positivity)
    calc
      Z (i+m+j) - C*W ≤ K * ρ^j * (M^m)^2 := by linarith only [hgood]
      _ ≤ K * ρ^j * Y^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) htime 2) (by positivity)

end AstraLive

namespace AstraLive

theorem twoBounds {M K ρ r z : ℝ} {n m j : ℕ}
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hρ : 0 < ρ) (hslow : 2*M*ρ^n ≤ 1)
    (hr : 0 ≤ r) (hz : 0 ≤ z)
    (htime : M^m ≤ M^3*(1+r))
    (hfirst : z ≤ M^(j+1)*(M^3*(1+r))*r)
    (hsecond : z ≤ K*ρ^j*(M^3*(1+r))^2) :
    (2:ℝ)^(m+j)*z^(n+1) ≤
      M*K^n*(M^3)^(2*(n+1))*(r*(1+r)^(2*(n+1))) := by
  have hM0 : 0 ≤ M := by linarith
  have hK0 : 0 ≤ K := by linarith
  let Y := M^3 * (1+r)
  have hY : 0 ≤ Y := by
    unfold Y
    positivity
  have hwait : (2:ℝ)^m ≤ Y :=
    (pow_le_pow_left₀ (by positivity) hM m).trans htime
  have hdecay : (2*M*ρ^n)^j ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hslow j
  have hprod : z^n * z ≤ (K*ρ^j*Y^2)^n * (M^(j+1)*Y*r) :=
    mul_le_mul (pow_le_pow_left₀ hz hsecond n) hfirst hz (by positivity)
  calc
    _ = (2:ℝ)^m * 2^j * (z^n * z) := by
      rw [pow_add (2:ℝ) m j, pow_succ z n]
    _ ≤ Y * 2^j * ((K*ρ^j*Y^2)^n * (M^(j+1)*Y*r)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hwait (by positivity))
        hprod (by positivity) (by positivity)
    _ = (2*M*ρ^n)^j * (M*K^n*Y^(2*(n+1))*r) := by
      rw [mul_pow (K*ρ^j) (Y^2) n, mul_pow K (ρ^j) n,
          mul_pow (2*M) (ρ^n) j, mul_pow (2:ℝ) M j,
          ← pow_mul ρ j n, ← pow_mul ρ n j, Nat.mul_comm j n,
          pow_succ M j, pow_mul Y 2 (n+1), pow_succ (Y^2) n, pow_two Y]
      ring
    _ ≤ 1 * (M*K^n*Y^(2*(n+1))*r) :=
      mul_le_mul_of_nonneg_right hdecay (by positivity)
    _ = _ := by
      unfold Y
      rw [one_mul, mul_pow (M^3) (1+r) (2*(n+1))]
      ring

end AstraLive

namespace AstraLive

theorem totalEstimate {X : ℕ → ℝ} {ok : ℕ → Prop}
    {B R W x w : ℝ} {i m j n : ℕ}
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hW : 0 ≤ W) (hx : 0 ≤ x)
    (hX : ∀ k, 0 ≤ X k) (hinit : X 0 = x + W)
    (hloss : ∀ k, ok k → ¬ ok (k+1) → X (k+1) ≤ R * W)
    (hi : i = 0 ∨ ∃ u : ℕ, i = u+1 ∧ ok u ∧ ¬ ok i)
    (hbound : (2:ℝ)^(m+j)*w^(n+1) ≤ B*(X i*(1+X i)^(2*(n+1)))) :
    let F := fun v : ℝ => v * (1+v)^(2*(n+1))
    (2:ℝ)^(i+m+j)*w^(n+1) ≤ B * (F (2*x) + 2^(i+m+j) * F ((R+2)*W)) := by
  let F := fun v : ℝ => v * (1+v)^(2*(n+1))
  change (2:ℝ)^(i+m+j)*w^(n+1) ≤ B * (F (2*x) + 2^(i+m+j) * F ((R+2)*W))
  have hnn (v : ℝ) (hv : 0 ≤ v) : 0 ≤ F v :=
    mul_nonneg hv (pow_nonneg (add_nonneg zero_le_one hv) _)
  have hmono (v : ℝ) (hv : X i ≤ v) : F (X i) ≤ F v := by
    have ha : 0 ≤ 1 + X i := add_nonneg zero_le_one (hX i)
    have hb : 1 + X i ≤ 1 + v := by linarith only [hv]
    exact mul_le_mul hv (pow_le_pow_left₀ ha hb _) (pow_nonneg ha _) ((hX i).trans hv)
  have htime : (2:ℝ)^i ≤ 2^(i+m+j) :=
    pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 2)
      ((Nat.le_add_right i m).trans (Nat.le_add_right (i+m) j))
  have hsplit : (2:ℝ)^i * F (X i) ≤ F (2*x) + 2^(i+m+j) * F ((R+2)*W) := by
    have hsmall (hr : X i ≤ (R+2)*W) :
        (2:ℝ)^i * F (X i) ≤ F (2*x) + 2^(i+m+j) * F ((R+2)*W) :=
      (mul_le_mul htime (hmono _ hr) (hnn _ (hX i)) (by positivity)).trans
        (le_add_of_nonneg_left (hnn _ (by positivity)))
    rcases hi with hi | ⟨u, hu, hok, hfail⟩
    · rcases le_total W x with hwx | hxw
      · have hr : X i ≤ 2*x := by rw [hi, hinit]; linarith only [hwx]
        have hrw : 0 ≤ (R+2)*W := mul_nonneg (by linarith only [hR]) hW
        rw [show (2:ℝ)^i = 1 by rw [hi, pow_zero], one_mul]
        exact (hmono _ hr).trans
          (le_add_of_nonneg_right (mul_nonneg (by positivity) (hnn _ hrw)))
      · apply hsmall
        rw [hi, hinit]
        exact (show x + W ≤ 2*W by linarith only [hxw]).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hR]) hW)
    · apply hsmall
      rw [hu] at hfail ⊢
      exact (hloss u hok hfail).trans (mul_le_mul_of_nonneg_right (by linarith) hW)
  calc
    (2:ℝ)^(i+m+j)*w^(n+1) = 2^i * (2^(m+j)*w^(n+1)) := by
      rw [Nat.add_assoc i m j, pow_add, mul_assoc]
    _ ≤ 2^i * (B * F (X i)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = B * (2^i * F (X i)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit hB

end AstraLive

theorem AstraLive.lossEstimate
    (M K R C ρ W x : ℝ) (n : ℕ)
    (hM : 2 ≤ M) (hK : 1 ≤ K) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hslow : 2 * M * ρ ^ n ≤ 1) (hW : 0 ≤ W) (hx : 0 ≤ x)
    (X Z : ℕ → ℝ) (ok : ℕ → Prop)
    (hX : ∀ k, 0 ≤ X k) (hinit : X 0 = x + W)
    (hstep : ∀ k, X (k+1) ≤ M * X k) (hobs : ∀ k, Z k ≤ M * X k)
    (hloss : ∀ k, ok k → ¬ ok (k+1) → X (k+1) ≤ R * W) :
    let start := fun i : ℕ => i = 0 ∨ ∃ u : ℕ, i = u+1 ∧ ok u ∧ ¬ ok i
    (∀ i m : ℕ, start i → (∀ u, u < m+2 → ¬ ok (i+u)) →
      M ^ (2*m) ≤ X (i+m+1)) →
    (∀ i m j : ℕ, start i → (∀ u, u < m → ¬ ok (i+u)) →
      (∀ u, u ≤ j → ok (i+m+u)) →
      Z (i+m+j) ≤ C*W + K * ρ^j * (M^m)^2) →
    let F := fun v : ℝ => v * (1+v)^(2*(n+1))
    ∀ k : ℕ, (2:ℝ)^k * (max (Z k - C*W) 0)^(n+1) ≤
      M * K^n * (M^3)^(2*(n+1)) * (F (2*x) + 2^k * F ((R+2)*W)) := by
  intro start hfail hgood F k
  obtain ⟨i, m, j, he, hi, hpast, hend⟩ := AstraLive.splitRun ok k
  have htime := AstraLive.delay hM hX hstep i m hpast (fun d => hfail i d hi)
  have hlast : j = 0 ∨ Z (i+m+j) ≤ C*W + K * ρ^j * (M^m)^2 := by
    rcases hend with ⟨hj, _⟩ | h
    · exact Or.inl hj
    · exact Or.inr (hgood i m j hi hpast h)
  obtain ⟨hfirst, hsecond⟩ :=
    AstraLive.envelopes hM hK hρ hW hC hX hstep hobs htime hlast
  have hb := AstraLive.twoBounds hM hK hρ hslow (hX i)
      (le_max_right (Z (i+m+j) - C*W) 0) htime hfirst hsecond
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < K := by linarith
  rw [he]
  exact AstraLive.totalEstimate (i := i) (m := m) (j := j) (n := n)
    (B := M*K^n*(M^3)^(2*(n+1))) (w := max (Z (i+m+j) - C*W) 0)
    (by positivity) hR hW hx hX hinit hloss hi hb
