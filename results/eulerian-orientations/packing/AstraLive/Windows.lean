import AstraLive.Finite
import AstraLive.Large
import AstraLive.Harmonic
import AstraLive.Margins
import AstraLive.Cuts

noncomputable section
open scoped Classical
open CircuitPorts PortLink Finset Real
namespace PortScale

variable {V : Type} [Fintype V] {r : ℕ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

theorem tune (e : Pairing (Port V r)) (M L K B A T : ℕ) (q X z H : ℝ)
    (hq : 3 ≤ q) (hd : q+1 = (2:ℝ)*r)
    (hx : 512 ≤ X) (hn : X^100 ≤ Fintype.card V) (hd' : q+1 ≤ X)
    (hL : L+1 = 2*A) (hB : B+1 = 2*T) (hA : 0 < A) (hT : A ≤ T)
    (hs : stock e univ 0 B q⁻¹ ≤ X^6) (hf : ((M*L : ℕ):ℝ) ≤ X^12)
    (hb : (B:ℝ) ≤ X^38) (hk : (K:ℝ) ≤ X) (ha : Fintype.card V ≤ q^A)
    (htail : (Fintype.card V:ℝ)*X ≤ 2^K) (hA' : q+1 ≤ (A:ℝ))
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hh : 2 ≤ H) (hu : H ≤ log (Fintype.card V))
    (hw : H ≤ ∑ j ∈ Ico (2*A) (2*T), z^j / (2 * (j:ℝ))) :
    ∃ a δ s : ℝ, exp (H-5/X-(q+1)/A) ≤ exp s - exp (2*s)/(2:ℝ)^K ∧
      L+1 = 2*A ∧ B+1 = 2*T ∧ 0 < A ∧ A ≤ T ∧
      q+1 = (2:ℝ)*r ∧ 3 ≤ q ∧ 1 < a ∧ a ≤ q ∧
      0 ≤ z ∧ z ≤ 1 ∧ 0 < δ ∧ 8*δ*B ≤ 1 ∧ 0 < Fintype.card V ∧ 0 ≤ s ∧
      2*(q+1)*(((M*L : ℕ) : ℝ)*δ + stock e univ 0 B q⁻¹) ≤
        (q-a)*Fintype.card V*δ ∧
      s + K*(B:ℝ)*δ + 8*δ*B*stock e univ 0 B q⁻¹ +
          (T-A : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/A*(q⁻¹)^A ≤
        ∑ j ∈ Ico (2*A) (2*T), z^j / (2 * (j:ℝ)) := by
  let a := q-1/X^40
  let δ := 1/X^50
  let s := H-3/X-(q+1)/A
  have xp : 0 < X := by linarith
  have q0 : 0 < q := by linarith
  have np : (0:ℝ) < Fintype.card V := (by positivity : 0 < X^100).trans_le hn
  have ap : (0:ℝ) < A := Nat.cast_pos.mpr hA
  have s0 : 0 ≤ s := by
    unfold s
    linarith only [hh,(div_le_one xp).mpr (by linarith : 3 ≤ X),(div_le_one ap).mpr hA']
  have es : exp s ≤ Fintype.card V := by
    rw [← exp_log np]
    apply exp_le_exp.mpr
    unfold s
    linarith [show 0 ≤ 3/X by positivity,show 0 ≤ (q+1)/(A:ℝ) by positivity]
  obtain ⟨pa,qa,loss,del,budget⟩ := margins X (Fintype.card V) q _ _ B K A
    hx hn hq hd' hs hf (Nat.cast_nonneg B) hb hk hA ha
  refine ⟨a,δ,s,?_,hL,hB,hA,hT,hd,hq,pa,qa,hz,hz',by unfold δ; positivity,
    loss,Nat.cast_pos.mp np,s0,del,?_⟩
  · rw [show H-5/X-(q+1)/A = s-2/X by unfold s; ring]
    exact tail X _ s K hx es htail
  · refine le_trans ?_ hw
    have le : (T-A:ℝ) ≤ B := by
      have lt : (T:ℝ) ≤ B := by exact_mod_cast (show T ≤ B by omega)
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans lt
    have h₀ : 0 ≤ 1-a/q := sub_nonneg.mpr ((div_le_one q0).mpr qa)
    have use := mul_le_mul_of_nonneg_right le h₀
    unfold s δ a
    unfold a at use
    linarith only [budget,use]

private theorem cap_log (x y z : ℝ) (N : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : N*log x + log y ≤ z) : x^N*y ≤ exp z := by
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hx, Real.exp_log hy] at h'
  exact h'

theorem high (e : Pairing (Port V r)) (X L B : ℕ) (q u : ℝ)
    (hx : 512 ≤ X) (hn : X^100 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 2*X^100)
    (hq : 3 ≤ q) (hd : q+1 = (2:ℝ)*r) (hd' : q+1 ≤ X)
    (hs : (X:ℝ)^6 ≤ stock e univ 0 B q⁻¹) (hu : 0 ≤ u) (hb : u*B ≤ log X) :
    packMean e X L * Fintype.card V ≤ Q e u := by
  have h₁ : 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card V from (by omega : 1 ≤ X).trans ((Nat.le_self_pow (by decide : 100 ≠ 0) X).trans hn))
  have h := abundant X (Fintype.card V) q _ (u*B) (by exact_mod_cast hx) h₁
    (by exact_mod_cast hn') hq hd' hs hb
  refine le_trans ?_ (large e B q u hd hu)
  refine le_trans (mul_le_mul_of_nonneg_right (cap_upper e X L) (Nat.cast_nonneg _)) ?_
  rw [← hd]
  have : 0 < q := by linarith
  rw [neg_mul]
  exact cap_log _ _ _ X (by positivity) (by linarith) h

theorem begin_bound (e : Pairing (Port V r)) (X : ℕ) (q : ℝ)
    (hx : 512 ≤ X) (hn : X^100 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 2*X^100)
    (hq : 3 ≤ q) (hd : q+1 = (2:ℝ)*r) (hd' : q+1 ≤ X)
    (htail : (Fintype.card V:ℝ)*X ≤ 2^X)
    (hs : stock e univ 0 (2*X^10-1) q⁻¹ ≤ (X:ℝ)^6)
    (hA' : q+1 ≤ log (Fintype.card V)/log q) :
    let A := ⌈log (Fintype.card V)/log q⌉₊
    exp ((log (2*(X:ℝ)^10) - log (2*A))/2 - 5/X - (q+1)/A) ≤
      packMean e X (2*X^10-1) := by
  intro A
  have xr : (512:ℝ) ≤ X := by exact_mod_cast hx
  have x : (1:ℝ) ≤ X := by linarith
  have n : (X:ℝ)^100 ≤ Fintype.card V := by exact_mod_cast hn
  obtain ⟨ha,ha',lo,hm,hu⟩ := start X (Fintype.card V) q xr n (by exact_mod_cast hn') hq
  let B := 2*X^10-1
  have hl : 2*A-1+1 = 2*A := by omega
  have hb : B+1 = 2*X^10 := by
    have hp : 0 < X^10 := pow_pos (by omega) _
    unfold B
    omega
  have len : (B:ℝ)+1 = 2*(X:ℝ)^10 := by exact_mod_cast hb
  have le : A ≤ X^10 := by
    have h : (A:ℝ) ≤ (X:ℝ)^10 := ha'.trans (pow_le_pow_right₀ x (by decide))
    exact_mod_cast h
  have b : (B:ℝ) ≤ (X:ℝ)^38 := by
    have hi : 2*(X:ℝ)^10 ≤ (X:ℝ)^38 := by
      rw [show (X:ℝ)^38 = (X:ℝ)^28 * (X:ℝ)^10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [le_self_pow₀ x (by decide : 28 ≠ 0)])
        (by positivity)
    linarith
  have h := PortHarmonic.plain (2*A-1) B (by omega)
  rw [hl,hb,← Nat.cast_one (R := ℝ),← Nat.cast_add,← Nat.cast_add,hl,hb] at h
  push_cast at h
  obtain ⟨a,δ,s,he,hall⟩ := tune e 0 (2*A-1) X B A (X^10) q X 1 _ hq hd xr n hd'
    hl hb ha le hs (by simp) b le_rfl lo htail
    (hA'.trans (Nat.le_ceil _)) (by norm_num) le_rfl (by linarith) hu h
  exact he.trans (PortLink.initial e _ _ _ _ _ q a δ s hall)

end PortScale
