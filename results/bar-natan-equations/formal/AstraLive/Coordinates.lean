import AstraLive.SeriesVars
import AstraLive.ExpLaw
import AstraLive.Implicit

namespace BarNatan
noncomputable section

private def qd (p : R × R) := (p.2 - p.1) * E (-u p)
private def qdt (p : R × R) := (swap p.2 - swap p.1) * E (-swap (u p))

private lemma e_eq (a : R) : e a = 1 + a * E a := rfl

private lemma x_nonzero : x ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single false 1)) h
  simp [x, MvPowerSeries.coeff_X] at hc

private lemma y_nonzero : y ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single true 1)) h
  simp [y, MvPowerSeries.coeff_X] at hc

private lemma s_nonzero : s ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff (Finsupp.single false 1)) h
  have hne : Finsupp.single false (1 : ℕ) ≠ Finsupp.single true 1 := by
    intro he
    have hfalse := congrArg (fun p : Bool →₀ ℕ => p false) he
    simp at hfalse
  simp [s, x, y, MvPowerSeries.coeff_X, hne] at hc

private lemma one_cc_ne {v : R} (h : cc v = 1) : v ≠ 0 := by
  intro hz
  rw [hz, map_zero] at h
  exact zero_ne_one h

private lemma e_inj_coord {a b : R} (ha : cc a = 0) (hb : cc b = 0)
    (h : e a = e b) : a = b := by
  obtain ⟨v, hv, hd⟩ := e_diff ha hb
  rw [h, sub_self] at hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right (one_cc_ne hv))

private lemma half_eq : s * half = x - t := by
  unfold s t
  calc
    _ = x * (half + half) - (x-y)*half := by ring
    _ = _ := by rw [half_add, mul_one]

private lemma swapped_u (p : R × R) :
    swap (u p) = x * swap p.2 + y * swap p.1 := by
  rw [u, map_add, map_mul, map_mul, sx, sy, add_comm]

private lemma bridge (p : R × R) (hr : r4 p) :
    1 + x * qd p = e x * (1 - x * qdt p) := by
  have h₁ : (1 - y * qd p) * E s = E x := by
    simpa only [r4, qd, mul_assoc] using hr
  have h₂ : (1 - x * qdt p) * E s = E y := by
    have hn : cc (-u p) = 0 := by simp
    have h := congrArg swap h₁
    simp only [qd, map_mul, map_sub, map_one, swap_E cs, swap_E cx, swap_E hn, map_neg,
      sy, sx, ss] at h
    exact h
  have h₃ : s * E s = x * E x + e x * y * E y := by
    calc
      _ = e s - 1 := by rw [e]; ring
      _ = e x * e y - 1 := by rw [s, e_add cx cy]
      _ = _ := by rw [e_eq x, e_eq y]; ring
  apply mul_left_cancel₀ y_nonzero
  apply mul_right_cancel₀ (one_cc_ne (E_cc cs))
  calc
    _ = s * E s - x * ((1-y*qd p) * E s) := by unfold s; ring
    _ = e x * y * E y := by rw [h₁, h₃]; ring
    _ = _ := by rw [← h₂]; ring

/-- Reexpress the second equation using R4 and its transpose. -/
private lemma second_coordinate (p : R × R) (hr : r4 p) :
    e x * s * (1 - x * E (-swap (u p)) * swap p.2) =
      y * (1 + x * (p.2 - p.1) * E (-u p)) + x * e (x - swap (u p)) := by
  have h : s * (1 - x * E (-swap (u p)) * swap p.2) =
      y * (1 - x * qdt p) + x * e (-swap (u p)) := by
    unfold qdt s
    rw [e, swapped_u]
    ring
  calc
    _ = e x * (y * (1 - x * qdt p) + x * e (-swap (u p))) := by rw [mul_assoc, h]
    _ = y * (e x * (1 - x * qdt p)) + x * (e x * e (-swap (u p))) := by ring
    _ = _ := by
      rw [← bridge p hr, sub_eq_add_neg x (swap (u p)),
        e_add cx (show cc (-swap (u p)) = 0 by rw [map_neg, swap_cc (cu p), neg_zero])]
      unfold qd
      ring

theorem solves_iff (p : R × R) : solves p ↔ r4 p ∧ swap (u p) = u p + t := by
  constructor
  · rintro ⟨hr, h⟩
    rw [second_coordinate p hr] at h
    have he := mul_left_cancel₀ x_nonzero (add_left_cancel h)
    have ha : cc (s * half - u p) = 0 := by simp
    have hb : cc (x - swap (u p)) = 0 := by simp [swap_cc (cu p)]
    have hdiff := e_inj_coord ha hb he
    refine ⟨hr, ?_⟩
    calc
      _ = x - (x - swap (u p)) := by ring
      _ = _ := by rw [← hdiff, half_eq]; ring
  · rintro ⟨hr, hw⟩
    have hdiff : s * half - u p = x - swap (u p) := by rw [half_eq, hw]; ring
    exact ⟨hr, by rw [second_coordinate p hr, hdiff]⟩

private lemma bridge_neg (p : R × R) (hr : r4 p) :
    E (-x) - e (-x) * qd p = qdt p := by
  have he : e (-x) * e x = 1 := by
    rw [← e_add (show cc (-x) = 0 by simp) cx, neg_add_cancel, e, zero_mul, add_zero]
  apply mul_left_cancel₀ x_nonzero
  calc
    _ = 1 - e (-x) * (1 + x * qd p) := by rw [e]; ring
    _ = _ := by rw [bridge p hr, ← mul_assoc, he]; ring

private lemma twist_left (p : R × R) :
    s * (swap p.2 * E (-swap (u p)) + e (-swap (u p)) * E (-s * half) * half) =
      1 + y * qdt p - e (-swap (u p) - s * half) := by
  have hn : cc (-swap (u p)) = 0 := by rw [map_neg, swap_cc (cu p), neg_zero]
  have hs : cc (-s * half) = 0 := by simp
  rw [show -swap (u p) - s * half = -swap (u p) + (-s * half) by ring, e_add hn hs]
  unfold qdt
  rw [e_eq (-s * half), e_eq (-swap (u p)), swapped_u]
  unfold s
  ring

private lemma twist_right (p : R × R) (hr : r4 p) :
    s * (E (-x) + e (-x) * p.1 * E (-u p)) =
      1 + y * qdt p - e (-x - u p) := by
  calc
    _ = s * E (-x) + e (-x) * (1 - y*qd p) - e (-x - u p) := by
      rw [sub_eq_add_neg (-x) (u p), e_add (show cc (-x) = 0 by simp) (show cc (-u p) = 0 by simp)]
      unfold qd
      rw [e_eq (-u p)]
      unfold s u
      ring
    _ = 1 + y * (E (-x) - e (-x) * qd p) - e (-x - u p) := by
      unfold s
      rw [e_eq (-x)]
      ring
    _ = _ := by rw [bridge_neg p hr]

private lemma balance_shift (p : R × R) (hb : p.2 = swap p.1 + half) :
    swap (u p) = u p + t := by
  rw [swapped_u, u, hb, map_add, swap_swap, shalf, t]
  ring

theorem twist_iff (p : R × R) : (r4 p ∧ twist p) ↔ (solves p ∧ p.2 = swap p.1 + half) := by
  rw [solves_iff]
  constructor
  · rintro ⟨hr, ht⟩
    have hb := ht.2.1.symm
    exact ⟨⟨hr, balance_shift p hb⟩, hb⟩
  · rintro ⟨⟨hr, hw⟩, hb⟩
    have hd : -swap (u p) - s * half = -x - u p := by rw [hw, half_eq]; ring
    refine ⟨hr, ?_, hb.symm, congrArg e hd, ?_⟩
    · rw [hb, map_add, swap_swap, shalf, add_assoc, half_add, add_comm]
    · apply mul_left_cancel₀ s_nonzero
      rw [twist_left, twist_right p hr, hd]

end
end BarNatan
