import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DirectedThinning

abbrev Event := List Bool → Bool

def prob : List ℝ → Event → ℝ
  | [], A => if A [] then 1 else 0
  | p :: ps, A => (1 - p) * prob ps (fun u => A (false :: u)) +
      p * prob ps (fun u => A (true :: u))

noncomputable def joint (t : ℝ) : List ℝ → Event → Event → ℝ
  | [], A, D => if A [] && D [] then 1 else 0
  | p :: ps, A, D =>
    (1 - p) * joint t ps (fun u => A (false :: u)) (fun u => D (false :: u)) +
    (p - p * p ^ t) * joint t ps (fun u => A (false :: u)) (fun u => D (true :: u)) +
    (p * p ^ t) * joint t ps (fun u => A (true :: u)) (fun u => D (true :: u))

private lemma mass (ps : List ℝ) (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (A B : Event)
    (h : ∀ u, A u ≤ B u) : 0 ≤ prob ps A ∧ prob ps A ≤ prob ps B := by
  induction ps generalizing A B with
  | nil =>
    have hh := h []
    simp only [prob]
    split_ifs <;> simp_all [Bool.le_iff_imp]
  | cons p ps ih =>
    obtain ⟨h0,h1⟩ := hp p (by simp)
    have hw := sub_nonneg.mpr h1
    have hps : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hp q (by simp [hq])
    obtain ⟨a0,b0⟩ := ih hps (fun u => A (false :: u)) (fun u => B (false :: u))
      (fun u => h _)
    obtain ⟨a1,b1⟩ := ih hps (fun u => A (true :: u)) (fun u => B (true :: u))
      (fun u => h _)
    simp only [prob]
    exact ⟨add_nonneg (mul_nonneg hw a0) (mul_nonneg h0 a1),
      add_le_add (mul_le_mul_of_nonneg_left b0 hw) (mul_le_mul_of_nonneg_left b1 h0)⟩

set_option maxHeartbeats 800000 in
private lemma mix (p t x y a b c : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hy : x ≤ y)
    (hb : 0 ≤ b) (hab : b ≤ a) (hbc : b ≤ c) :
    (1 - p) * (a * x ^ t) + (p - p * p ^ t) * (b * x ^ t) +
        (p * p ^ t) * (c * y ^ t) ≤
      ((1 - p) * a + p * c) * ((1 - p) * x + p * y) ^ t := by
  have hw := sub_nonneg.mpr hp'
  have hy0 := hx.trans hy
  have x0 := Real.rpow_nonneg hx t
  have y0 := Real.rpow_nonneg hy0 t
  have j := (convexOn_rpow ((one_le_inv₀ ht).mpr ht')).2
    (show x ^ t ∈ Set.Ici 0 from x0) (show y ^ t ∈ Set.Ici 0 from y0)
    hw hp (by ring)
  simp only [smul_eq_mul, Real.rpow_rpow_inv hx ht.ne', Real.rpow_rpow_inv hy0 ht.ne'] at j
  have l0 := add_nonneg (mul_nonneg hw x0) (mul_nonneg hp y0)
  have j' := Real.rpow_le_rpow (Real.rpow_nonneg l0 t⁻¹) j ht.le
  rw [Real.rpow_inv_rpow l0 ht.ne'] at j'
  have ex := Real.rpow_le_rpow hx
    (show x ≤ (1 - p) * x + p * y by linarith only [mul_le_mul_of_nonneg_left hy hp]) ht.le
  have ey := Real.rpow_le_rpow (mul_nonneg hp hy0)
    (le_add_of_nonneg_left (mul_nonneg hw hx)) ht.le
  rw [Real.mul_rpow hp hy0] at ey
  have ew : 0 ≤ p - p * p ^ t := sub_nonneg.mpr
    (mul_le_of_le_one_right hp (Real.rpow_le_one hp hp' ht.le))
  linarith only [mul_le_mul_of_nonneg_left j' hb,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hy ht.le) (mul_nonneg ew hb),
    mul_le_mul_of_nonneg_left ex (mul_nonneg hw (sub_nonneg.mpr hab)),
    mul_le_mul_of_nonneg_left ey (mul_nonneg hp (sub_nonneg.mpr hbc))]

set_option maxHeartbeats 1200000 in
theorem directed (ps : List ℝ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hp : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (A D : Event)
    (ha : ∀ u v, List.Forall₂ (· ≤ ·) u v → A u ≤ A v)
    (hd : ∀ u v, List.Forall₂ (· ≤ ·) u v → D v ≤ D u) :
    joint t ps A D ≤ prob ps (fun u => A u && D u) * (prob ps A) ^ t := by
  induction ps generalizing A D with
  | nil =>
    cases e : A [] <;> simp [prob, joint, e]
  | cons p ps ih =>
    obtain ⟨h0,h1⟩ := hp p (by simp)
    have hw := sub_nonneg.mpr h1
    have hps : ∀ q ∈ ps, 0 ≤ q ∧ q ≤ 1 := fun q hq => hp q (by simp [hq])
    have hstep (i j : Bool) :=
      ih hps (fun u => A (i :: u)) (fun u => D (j :: u))
        (fun _ _ r => ha _ _ (.cons le_rfl r)) (fun _ _ r => hd _ _ (.cons le_rfl r))
    have hA (u : List Bool) : A (false :: u) ≤ A (true :: u) :=
      ha _ _ (.cons (Bool.false_le _) (List.forall₂_refl _))
    have hD (u : List Bool) : D (true :: u) ≤ D (false :: u) :=
      hd _ _ (.cons (Bool.false_le _) (List.forall₂_refl _))
    have qa := mass ps hps (fun u => A (false :: u)) (fun u => A (true :: u)) hA
    have qb := mass ps hps (fun u => A (false :: u) && D (true :: u))
      (fun u => A (false :: u) && D (false :: u)) (by
        intro u
        simp only [Bool.le_iff_imp, Bool.and_eq_true]
        exact fun h => ⟨h.1, Bool.le_iff_imp.mp (hD u) h.2⟩)
    have qc := mass ps hps (fun u => A (false :: u) && D (true :: u))
      (fun u => A (true :: u) && D (true :: u)) (by
        intro u
        simp only [Bool.le_iff_imp, Bool.and_eq_true]
        exact fun h => ⟨Bool.le_iff_imp.mp (hA u) h.1, h.2⟩)
    have ew : 0 ≤ p - p * p ^ t := sub_nonneg.mpr
      (mul_le_of_le_one_right h0 (Real.rpow_le_one h0 h1 ht.le))
    simp only [prob, joint]
    exact (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (hstep false false) hw)
      (mul_le_mul_of_nonneg_left (hstep false true) ew))
      (mul_le_mul_of_nonneg_left (hstep true true)
        (mul_nonneg h0 (Real.rpow_nonneg h0 t)))).trans
      (mix p t _ _ _ _ _ h0 h1 ht ht' qa.1 qa.2 qb.1 qb.2 qc.2)

end DirectedThinning
