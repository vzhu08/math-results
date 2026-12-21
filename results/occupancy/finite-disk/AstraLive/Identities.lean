import AstraLive.Model

open Finset
namespace Vacancy

variable {α Ω : Type*} [DecidableEq α] [Fintype Ω] {B : ℕ}

/-- The new factor contributes its nonconstant term precisely when
every row misses the new label. No restricted law is renormalized. -/
theorem insert_Z (w : α → ℂ) (i : α) (rs : List (Row α Ω B)) (J : Finset α) (hi : i ∉ J) :
    Z w rs (insert i J) = Z w rs J + w i * Z w (rs.map (Row.ban i)) J := by
  induction rs generalizing J with
  | nil => simp [Z, prod_insert hi, add_mul]
  | cons r rs ih =>
    rw [Z, Z, List.map_cons, Z, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : i ∈ r.hit a
    · have hs : insert i J \ r.hit a = J \ r.hit a := by
        ext j
        by_cases hj : j = i
        · simp [hj, h]
        · simp [hj]
      simp [hs, Row.ban, h]
    · have hs : insert i J \ r.hit a = insert i (J \ r.hit a) := by
        ext j
        by_cases hj : j = i
        · simp [hj, h]
        · simp [hj]
      rw [hs, ih _ (fun hj => hi (mem_sdiff.mp hj).1)]
      simp only [Row.ban, ite_eq_right h, mul_add, mul_left_comm (r.p a : ℂ) (w i)]

theorem swap_Z (w : α → ℂ) (r s : Row α Ω B) (rs : List (Row α Ω B)) (J : Finset α) :
    Z w (r :: s :: rs) J = Z w (s :: r :: rs) J := by
  simp only [Z, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hs : (J \ r.hit a) \ s.hit b = (J \ s.hit b) \ r.hit a := by
    ext j
    simp only [mem_sdiff, and_assoc, and_left_comm, and_comm]
  rw [hs, mul_left_comm]

theorem empty_Z (w : α → ℂ) (rs : List (Row α Ω B))
    (h : ∀ r ∈ rs, ∑ a, r.p a = 1) : Z w rs ∅ = 1 := by
  induction rs with
  | nil => simp [Z]
  | cons r rs ih =>
    have hr := h r (by simp)
    have htail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp [Z, htail, ← Complex.ofReal_sum, hr]

end Vacancy
