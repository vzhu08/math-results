import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OrbitWidth.amplify
    {X I : Type*} [Fintype I] (B : Finset X) (small exceptional regular : Finset I)
    (cover : ∀ i, i ∈ small ∨ i ∈ exceptional ∨ i ∈ regular)
    (R T C : ℝ) (hR : 1 < R)
    (P : X → I → ℝ) (nn : ∀ x i, 0 ≤ P x i)
    (hit : ∀ x ∈ B, 1 ≤ ∑ i, P x i)
    (low : ∀ x ∈ B, ∑ i ∈ regular, P x i ≤ 1/R)
    (bs : ∑ i ∈ small, ∑ x ∈ B, P x i ≤ C*T + 800*T/R)
    (be : ∑ i ∈ exceptional, ∑ x ∈ B, P x i ≤ 4*T/R) :
    (B.card : ℝ) ≤ T * (C + 804/R) / (1-1/R) := by
  classical
  have hu : small ∪ exceptional ∪ regular = Finset.univ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_univ,iff_true,or_assoc]
    exact cover i
  have add (x : X) (U V : Finset I) :
      ∑ i ∈ U ∪ V, P x i ≤ ∑ i ∈ U, P x i + ∑ i ∈ V, P x i := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => nn x i))
  have step (x : X) (hx : x ∈ B) :
      1 - 1/R ≤ ∑ i ∈ small, P x i + ∑ i ∈ exceptional, P x i := by
    have h := add x (small ∪ exceptional) regular
    rw [hu] at h
    linarith only [h,add x small exceptional,hit x hx,low x hx]
  have hpos : 0 < 1 - 1/R := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ (zero_lt_one.trans hR)).mpr (by simpa using hR)
  apply (le_div_iff₀ hpos).mpr
  calc
    _ = ∑ _x ∈ B, (1 - 1/R) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ B, (∑ i ∈ small, P x i + ∑ i ∈ exceptional, P x i) :=
      Finset.sum_le_sum step
    _ = (∑ i ∈ small, ∑ x ∈ B, P x i) + ∑ i ∈ exceptional, ∑ x ∈ B, P x i := by
      rw [Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
    _ ≤ C*T + 800*T/R + 4*T/R := add_le_add bs be
    _ = T * (C + 804/R) := by ring
