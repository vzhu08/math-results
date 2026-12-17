import AstraLive.Support

/-! Contact with a quarter disk is explicit. Positivity travels along the path. -/
noncomputable section
open Finset
namespace Wiener
variable {n : ℕ} {A l : ℝ} {t d : Vec n}

private lemma one_coordinate (ht : ∑ i, t i = A) (hd : disks t d)
    (hs : ∀ u v : Vec n, disks u v → lin d v + l*((∑ i, u i)-A) ≤ lin d d)
    (i : V n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x^2 + y^2 ≤ 1) :
    l*x + neighbors d i*y ≤ l*t i + neighbors d i*d i := by
  let u := fun j => t j + if j = i then x-t i else 0
  let v := fun j => d j + if j = i then y-d i else 0
  have hd' : disks u v := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [u, v] using (show 0 ≤ x ∧ 0 ≤ y ∧ x^2 + y^2 ≤ 1 from ⟨hx, hy, he⟩)
    · simpa [u, v, hj] using hd j
  have h1 : ∑ j, u j = A + (x-t i) := by simp [u, sum_add_distrib, ht]
  have h2 : lin d v = lin d d + neighbors d i*(y-d i) := by
    simp [lin, v, mul_add, sum_add_distrib]
  have h := hs u v hd'
  rw [h1, h2] at h
  linarith only [h]

private lemma disk_contact {b t d : ℝ} (hl : 0 ≤ l) (hb : 0 < b)
    (he : t^2 + d^2 ≤ 1)
    (h : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x^2 + y^2 ≤ 1 → l*x + b*y ≤ l*t + b*d) :
    t^2 + d^2 = 1 ∧ 0 < d ∧ t*b = l*d ∧ (l = 0 → t = 0) ∧ (0 < l → 0 < t) := by
  let r := Real.sqrt (l^2 + b^2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = l^2 + b^2 := Real.sq_sqrt (by positivity)
  have hu : (l/r)^2 + (b/r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)]
  have hmax := h (div_nonneg hl hr.le) (div_pos hb hr).le hu.le
  have high : 1 ≤ t*(l/r) + d*(b/r) := by
    have hh : l*(l/r) + b*(b/r) = r := by field_simp; nlinarith
    rw [hh] at hmax
    field_simp
    linarith
  have hzero : (t-l/r)^2 + (d-b/r)^2 ≤ 0 := by linarith only [he, hu, high]
  have ht : t = l/r := by nlinarith [sq_nonneg (d-b/r)]
  have hd : d = b/r := by nlinarith [sq_nonneg (t-l/r)]
  rw [ht,hd]
  exact ⟨hu, div_pos hb hr, by ring, fun h0 => by rw [h0,zero_div], fun hp => div_pos hp hr⟩

private lemma spread (hd : ∀ i, 0 ≤ d i) (hp : 0 < path d)
    (step : ∀ i, 0 < neighbors d i → 0 < d i) : ∀ i, 0 < d i := by
  have iff0 (i : V n) : 0 < d 0 ↔ 0 < d i := by
    induction i using Fin.induction with
    | zero => exact Iff.rfl
    | succ k ih =>
      refine ih.trans ⟨fun h => step _ (h.trans_le (neighbor_edge hd k).2), ?_⟩
      exact fun h => step _ (h.trans_le (neighbor_edge hd k).1)
  have h0 : 0 < d 0 := by
    by_contra hh
    have hz (i : V n) : d i = 0 := le_antisymm
      (le_of_not_gt (mt (iff0 i).mpr hh)) (hd i)
    simp [path, hz] at hp
  exact fun i => (iff0 i).mp h0

theorem stationary_exists (hn : 0 < n) (ha : 0 < A) (hb : A < (n : ℝ)+1) :
    ∃ t d : Vec n, ∃ l : ℝ, stationary A t d l := by
  obtain ⟨t,d,hd,ht,hp,hm⟩ := peak_exists hn ha hb
  obtain ⟨l,hl,hs⟩ := support ha hb hd (fun _ _ => first_order hd ht hp hm)
  have hc (i : V n) (hi : 0 < neighbors d i) :=
    disk_contact hl hi (hd i).2.2 (one_coordinate ht hd hs i)
  have hd0 (i : V n) := (hd i).2.1
  have hd' := spread hd0 hp (fun i hi => (hc i hi).2.1)
  have hb' (i : V n) : 0 < neighbors d i := by
    induction i using Fin.cases with
    | zero =>
      let k : Fin n := ⟨0,hn⟩
      exact (hd' k.succ).trans_le (neighbor_edge hd0 k).1
    | succ k => exact (hd' k.castSucc).trans_le (neighbor_edge hd0 k).2
  have hl' : 0 < l := by
    by_contra! h
    have hz (i : V n) : t i = 0 := (hc i (hb' i)).2.2.2.1 (le_antisymm h hl)
    simp [hz] at ht
    linarith
  exact ⟨t,d,l, ⟨ht, fun i => ⟨(hd i).1, hd0 i, (hc i (hb' i)).1⟩⟩, hl',
    fun i => ⟨(hc i (hb' i)).2.2.2.2 hl', hd' i, (hc i (hb' i)).2.2.1⟩⟩

end Wiener
