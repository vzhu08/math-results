import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Real
namespace PortScale

set_option maxRecDepth 4096

theorem log_four (X : ℝ) (hx : 512 ≤ X) : 4 ≤ log X := by
  have htwo : (1 : ℝ) / 2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlog := Real.log_le_log (show (0 : ℝ) < 512 by norm_num) hx
  rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  linarith


private theorem logs (X n : ℝ) (hx : 512 ≤ X) (hn : X^100 ≤ n) (hn' : n ≤ 2*X^100) :
    0 < X ∧ 0 < n ∧ 4 ≤ log X ∧ 100*log X ≤ log n ∧
      log n ≤ 101*X ∧ 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have xp : 0 < X := by linarith
  have np : 0 < n := (by positivity : 0 < X^100).trans_le hn
  have low := log_le_log (by positivity) hn
  have high := log_le_log np hn'
  rw [log_mul (by norm_num) (by positivity)] at high
  rw [log_pow] at low high
  norm_num at low high
  have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at l2
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  exact ⟨xp,np,log_four _ hx,low,by linarith [log_le_sub_one_of_pos xp],
    by norm_num at l2; linarith,by linarith⟩

theorem start (X n q : ℝ) (hx : 512 ≤ X) (hn : X^100 ≤ n) (hn' : n ≤ 2*X^100)
    (hq : 3 ≤ q) :
    let A := ⌈log n / log q⌉₊
    0 < A ∧ (A:ℝ) ≤ X^2 ∧ n ≤ q^A ∧
      3 ≤ (log (2*X^10) - log (2*A))/2 ∧
      (log (2*X^10) - log (2*A))/2 ≤ log n := by
  obtain ⟨xp,np,lx,ln,un,l2,u2⟩ := logs X n hx hn hn'
  have lq : 1/2 ≤ log q := l2.trans (log_le_log (by norm_num) (by linarith))
  have qp : 0 < q := by linarith
  have pq : 0 < log q := by linarith
  intro A
  have hp : 0 < log n / log q := div_pos (by linarith) pq
  have lo : log n / log q ≤ A := Nat.le_ceil _
  have ha : 0 < (A:ℝ) := hp.trans_le lo
  have hi : (A:ℝ) < log n / log q + 1 := Nat.ceil_lt_add_one hp.le
  have a : (A:ℝ) ≤ X^2 := by
    have he : log n / log q ≤ 202*X := (div_le_iff₀ pq).mpr (by nlinarith)
    nlinarith
  refine ⟨Nat.cast_pos.mp ha,a,?_,?_,?_⟩
  · apply (log_le_log_iff np (by positivity)).mp
    rw [log_pow]
    exact (div_le_iff₀ pq).mp lo
  · have la := log_le_log ha a
    rw [log_pow] at la
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) ha.ne',log_pow]
    norm_num at la ⊢
    linarith
  · have one : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A from Nat.cast_pos.mp ha)
    have al := log_nonneg (by linarith : (1:ℝ) ≤ 2*(A:ℝ))
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith

theorem move (X Y n R : ℝ) (hx : 512 ≤ X) (hy : 1 ≤ Y)
    (hn : X^100 ≤ n) (hn' : n ≤ 2*X^100) (hy' : Y^10 ≤ X^8) (hl : X^7 ≤ Y^10)
    (hR : 0 < R) (hR' : R ≤ X^64) :
    let D := n*(2*Y^10)/X^80
    let H := (log n + log (2*Y^10) - log (X^80) - log (2*X^10))/2
    X^2 ≤ D ∧ 3 ≤ H ∧ H ≤ log n ∧
    ∀ B : ℝ, (1-3/X)*D ≤ B+1 → B+1 ≤ (1-2/X)*D →
      2*X^10 ≤ B+1 ∧ B ≤ X^38 ∧ R*(1+1/X^10)/n*B ≤ log X ∧
      X^80*B/n ≤ (1-1/X)*(2*Y^10-1) := by
  obtain ⟨xp,np,lx,ln,un,l2,u2⟩ := logs X n hx hn hn'
  have x : 1 ≤ X := by linarith
  have yp : 0 < Y := by linarith
  have y : 1 ≤ Y^10 := one_le_pow₀ hy
  have z : X ≤ Y^10 := (le_self_pow₀ x (by decide : 7 ≠ 0)).trans hl
  intro D H
  have d₀ : 2*X^20 ≤ D := by
    unfold D
    calc
      _ = X^100*(2*1)/X^80 := by field_simp
      _ ≤ _ := by gcongr
  have d₁ : D ≤ 4*X^28 := by
    unfold D
    calc
      _ ≤ 2*X^100*(2*X^8)/X^80 := by gcongr
      _ = _ := by field_simp; norm_num
  have li := log_le_log (by positivity) hy'
  have lp := log_nonneg y
  have he : H = (log n + log (Y^10) - 90*log X)/2 := by
    unfold H
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow X,log_pow X]
    norm_num
    ring
  rw [log_pow X] at li
  rw [log_pow Y] at lp he
  norm_num at li lp he
  have d : X^2 ≤ D := by
    refine le_trans ?_ d₀
    linarith [pow_le_pow_right₀ x (by decide : 2 ≤ 20),show 0 ≤ X^20 by positivity]
  refine ⟨d,by linarith,by linarith,?_⟩
  intro B h₁ h₂
  have b : B ≤ D := by
    have h : 0 ≤ D := by linarith [sq_nonneg X]
    linarith [mul_le_of_le_one_left h (sub_le_self (1:ℝ) (by positivity : 0 ≤ 2/X))]
  refine ⟨?_,?_,?_,?_⟩
  · have h : (1:ℝ)/2 ≤ 1-3/X := by field_simp; linarith
    have ge : 2*X^10 ≤ X^20 := by
      rw [show X^20 = X^10 * X^10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ x (by decide : 10 ≠ 0)])
        (by positivity)
    exact ge.trans ((by linarith : X^20 ≤ (1:ℝ)/2 * (2*X^20)).trans
      ((mul_le_mul h d₀ (by positivity) (by linarith)).trans h₁))
  · refine (b.trans d₁).trans ?_
    rw [show X^38 = X^10 * X^28 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ x (by decide : 10 ≠ 0)])
      (by positivity)
  · have small : 1+1/X^10 ≤ 2 := by
      linarith [(div_le_one (by positivity : 0 < X^10)).mpr (one_le_pow₀ x)]
    calc
      _ ≤ R*(1+1/X^10)/n*D := mul_le_mul_of_nonneg_left b (by positivity)
      _ = R*(1+1/X^10)*(2*Y^10)/X^80 := by unfold D; field_simp
      _ ≤ X^64*2*(2*X^8)/X^80 := by gcongr
      _ = 4/X^8 := by field_simp; norm_num
      _ ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ x)
      _ ≤ _ := lx
  · have hb : X^80*(B+1)/n ≤ (1-2/X)*(2*Y^10) := by
      calc
        _ ≤ X^80*((1-2/X)*D)/n := by gcongr
        _ = _ := by unfold D; field_simp
    have le : (1-2/X)*(2*Y^10) ≤ (1-1/X)*(2*Y^10-1) := by
      field_simp
      nlinarith
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : B ≤ B+1) (by positivity : 0 ≤ X^80)) np.le).trans
        (hb.trans le)

theorem stop (X n R : ℝ) (hx : 512 ≤ X) (hn : X^100 ≤ n) (hn' : n ≤ 2*X^100)
    (hR : X^64 ≤ R) (hR' : R ≤ 2*X^80) :
    let u := R*(1+1/X^10)/n
    let H := (log n - log R - log (2*X^10))/2
    let T := ⌊log X/(2*u)⌋₊
    let D := 2*(T:ℝ)
    0 < u ∧ 3 ≤ H ∧ H ≤ log n ∧
    2*X^10 ≤ D ∧ D ≤ X^38 ∧ u*D ≤ log X ∧
    (1+u)/(u*D) ≤ 4/log X ∧ u*X^12 ≤ 1/X ∧
    log u ≤ log R - log n + 1/X := by
  obtain ⟨xp,np,lx,ln,un,l2,u2⟩ := logs X n hx hn hn'
  have x : 1 ≤ X := by linarith
  have rp : 0 < R := (by positivity : 0 < X^64).trans_le hR
  have lg : 0 < log X := by linarith
  intro u H T D
  have up : 0 < u := by unfold u; positivity
  have sm : 1+1/X^10 ≤ 2 := by
    linarith [(div_le_one (by positivity : 0 < X^10)).mpr (one_le_pow₀ x)]
  have one : 1 ≤ 1+1/X^10 := le_add_of_nonneg_right (by positivity)
  have lo : 1/(2*X^36) ≤ u := by
    unfold u
    calc
      _ = X^64*1/(2*X^100) := by field_simp
      _ ≤ _ := by gcongr
  have hi : u ≤ 4/X^20 := by
    unfold u
    calc
      _ ≤ 2*X^80*2/X^100 := by gcongr
      _ = _ := by field_simp; norm_num
  have small : u ≤ 1 := by
    refine hi.trans ((div_le_one (by positivity : 0 < X^20)).mpr ?_)
    linarith [le_self_pow₀ x (by decide : 20 ≠ 0)]
  have du : u*D ≤ log X := by
    have ht : (T:ℝ) ≤ log X/(2*u) := Nat.floor_le (by positivity)
    unfold D
    linarith [(le_div_iff₀ (by positivity : 0 < 2*u)).mp ht]
  have dl : log X/2 ≤ u*D := by
    have ht : log X/(2*u) < (T:ℝ)+1 := Nat.lt_floor_add_one _
    unfold D
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*u)).mp ht]
  have low : 2*X^10 ≤ D := by
    apply le_of_mul_le_mul_left _ up
    calc
      _ ≤ 4/X^20 * (2*X^10) := by gcongr
      _ = 8/X^10 := by field_simp; norm_num
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by
        linarith [le_self_pow₀ x (by decide : 10 ≠ 0)])
      _ ≤ _ := by linarith
  have high : D ≤ X^38 := by
    apply le_of_mul_le_mul_left _ up
    calc
      _ ≤ log X := du
      _ ≤ X := by linarith [log_le_sub_one_of_pos xp]
      _ ≤ 1/(2*X^36)*X^38 := by field_simp; linarith
      _ ≤ _ := by gcongr
  have rr := log_le_log rp hR'
  have ll := log_le_log (by positivity) hR
  rw [log_mul (by norm_num) (by positivity),log_pow] at rr
  rw [log_pow] at ll
  unfold H
  rw [log_mul (by norm_num) (by positivity),log_pow]
  norm_num at rr ll ⊢
  refine ⟨up,by linarith,by linarith,low,high,du,?_,?_,?_⟩
  · apply (div_le_div_iff₀ (by linarith : 0 < u*D) lg).mpr
    nlinarith
  · calc
      _ ≤ 4/X^20*X^12 := by gcongr
      _ ≤ _ := by field_simp; linarith [le_self_pow₀ x (by decide : 7 ≠ 0)]
  · unfold u
    rw [log_div (by positivity) np.ne',log_mul rp.ne' (by positivity)]
    have lg' := log_le_sub_one_of_pos (by positivity : 0 < 1+1/X^10)
    have hh := one_div_le_one_div_of_le xp (le_self_pow₀ x (by decide : 10 ≠ 0))
    rw [one_div X] at hh
    linarith only [lg',hh]

end PortScale
