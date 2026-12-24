import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace StrongFKG

abbrev Event := List Bool → Bool

def prob : List ℝ → Event → ℝ
  | [], A => if A [] then 1 else 0
  | p :: ps, A => (1-p) * prob ps (fun u => A (false :: u)) +
      p * prob ps (fun u => A (true :: u))

def Cov (ps : List ℝ) (A B : Event) : ℝ :=
  prob ps (fun u => A u && B u) - prob ps A * prob ps B

def Increasing (A : Event) : Prop :=
  ∀ u v, List.Forall₂ (· ≤ ·) u v → A u ≤ A v

def influential : ℕ → Event → ℕ → Prop
  | 0, _, _ => False
  | n+1, A, 0 => ∃ u : List Bool, u.length = n ∧ A (false :: u) ≠ A (true :: u)
  | n+1, A, j+1 =>
      influential n (fun u => A (false :: u)) j ∨
      influential n (fun u => A (true :: u)) j

theorem prob_order_equality (ps : List ℝ) (A B : Event)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (hAB : ∀ u : List Bool, u.length = ps.length → A u ≤ B u) :
    prob ps A ≤ prob ps B ∧
      (prob ps A = prob ps B ↔ ∀ u : List Bool, u.length = ps.length → A u = B u) := by
  induction ps generalizing A B with
  | nil =>
      have h := hAB [] rfl
      have he :
          (∀ u : List Bool, u.length = ([] : List ℝ).length → A u = B u) ↔
            A [] = B [] := by
        constructor
        · exact fun H => H [] rfl
        · intro H u hu
          cases u with
          | nil => exact H
          | cons x xs => simp at hu
      rw [he]
      cases hA : A [] <;> cases hB : B [] <;>
        simp [prob, hA, hB, Bool.le_iff_imp] at h ⊢
  | cons p ps ih =>
      have hpp := hp p (by simp)
      have hp0 : 0 < p := hpp.1
      have hp1 : 0 < 1 - p := sub_pos.mpr hpp.2
      have hps : ∀ q ∈ ps, 0 < q ∧ q < 1 := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      have h0 := ih (fun u => A (false :: u)) (fun u => B (false :: u)) hps
        (by
          intro u hu
          exact hAB (false :: u) (by simp [hu]))
      have h1 := ih (fun u => A (true :: u)) (fun u => B (true :: u)) hps
        (by
          intro u hu
          exact hAB (true :: u) (by simp [hu]))
      rw [prob, prob]
      have hw0 := mul_le_mul_of_nonneg_left h0.1 hp1.le
      have hw1 := mul_le_mul_of_nonneg_left h1.1 hp0.le
      refine ⟨add_le_add hw0 hw1, ?_⟩
      constructor
      · intro he
        have e0 :
            prob ps (fun u => A (false :: u)) =
              prob ps (fun u => B (false :: u)) := by
          apply le_antisymm h0.1
          by_contra hn
          have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp1
          linarith
        have e1 :
            prob ps (fun u => A (true :: u)) =
              prob ps (fun u => B (true :: u)) := by
          apply le_antisymm h1.1
          by_contra hn
          have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hp0
          linarith
        intro u hu
        cases u with
        | nil => simp at hu
        | cons x xs =>
            have hlen : xs.length = ps.length := by simpa using hu
            cases x with
            | false => exact h0.2.mp e0 xs hlen
            | true => exact h1.2.mp e1 xs hlen
      · intro he
        have e0 := h0.2.mpr (by
          intro u hu
          exact he (false :: u) (by simp [hu]))
        have e1 := h1.2.mpr (by
          intro u hu
          exact he (true :: u) (by simp [hu]))
        rw [e0, e1]

private theorem influential_congr (n : ℕ) (A B : Event)
    (h : ∀ u : List Bool, u.length = n → A u = B u) (j : ℕ) :
    influential n A j ↔ influential n B j := by
  induction n generalizing A B j with
  | zero => simp [influential]
  | succ n ih =>
      have h0 : ∀ u : List Bool, u.length = n →
          A (false :: u) = B (false :: u) := by
        intro u hu
        exact h (false :: u) (by simp [hu])
      have h1 : ∀ u : List Bool, u.length = n →
          A (true :: u) = B (true :: u) := by
        intro u hu
        exact h (true :: u) (by simp [hu])
      cases j with
      | zero =>
          rw [influential, influential]
          constructor
          · rintro ⟨u, hu, hn⟩
            refine ⟨u, hu, ?_⟩
            rw [← h0 u hu, ← h1 u hu]
            exact hn
          · rintro ⟨u, hu, hn⟩
            refine ⟨u, hu, ?_⟩
            rw [h0 u hu, h1 u hu]
            exact hn
      | succ j =>
          rw [influential, influential]
          exact or_congr
            (ih (fun u => A (false :: u)) (fun u => B (false :: u)) h0 j)
            (ih (fun u => A (true :: u)) (fun u => B (true :: u)) h1 j)

private theorem boolList_refl (u : List Bool) :
    List.Forall₂ (· ≤ ·) u u := by
  induction u with
  | nil => exact .nil
  | cons x xs ih => exact .cons le_rfl ih

private theorem increasing_section (A : Event) (ha : Increasing A) (x : Bool) :
    Increasing (fun u => A (x :: u)) := by
  intro u v huv
  exact ha (x :: u) (x :: v) (.cons le_rfl huv)

private theorem increasing_head (A : Event) (ha : Increasing A) (u : List Bool) :
    A (false :: u) ≤ A (true :: u) := by
  exact ha (false :: u) (true :: u)
    (.cons (by decide) (boolList_refl u))

private theorem not_influential_zero (n : ℕ) (A : Event) :
    ¬ influential (n + 1) A 0 ↔
      ∀ u : List Bool, u.length = n → A (false :: u) = A (true :: u) := by
  rw [influential]
  constructor
  · intro h u hu
    by_contra hn
    exact h ⟨u, hu, hn⟩
  · intro h
    rintro ⟨u, hu, hn⟩
    exact hn (h u hu)

theorem harris_support_equality (ps : List ℝ) (A B : Event)
    (hp : ∀ p ∈ ps, 0 < p ∧ p < 1)
    (ha : Increasing A) (hb : Increasing B) :
    0 ≤ Cov ps A B ∧
      (Cov ps A B = 0 ↔ ∀ j : ℕ,
        ¬ (influential ps.length A j ∧ influential ps.length B j)) := by
  induction ps generalizing A B with
  | nil =>
      have hc : Cov [] A B = 0 := by
        cases hA : A [] <;> cases hB : B [] <;>
          norm_num [Cov, prob, hA, hB]
      rw [hc]
      simp [influential]
  | cons p ps ih =>
      have hpp := hp p (by simp)
      have hp0 : 0 < p := hpp.1
      have hp1 : 0 < 1 - p := sub_pos.mpr hpp.2
      have hps : ∀ q ∈ ps, 0 < q ∧ q < 1 := by
        intro q hq
        exact hp q (List.mem_cons_of_mem p hq)
      let A0 : Event := fun u => A (false :: u)
      let A1 : Event := fun u => A (true :: u)
      let B0 : Event := fun u => B (false :: u)
      let B1 : Event := fun u => B (true :: u)
      have ih0 := ih A0 B0 hps
        (increasing_section A ha false) (increasing_section B hb false)
      have ih1 := ih A1 B1 hps
        (increasing_section A ha true) (increasing_section B hb true)
      have oa := prob_order_equality ps A0 A1 hps
        (by
          intro u _
          exact increasing_head A ha u)
      have ob := prob_order_equality ps B0 B1 hps
        (by
          intro u _
          exact increasing_head B hb u)
      have da : 0 ≤ prob ps A1 - prob ps A0 := sub_nonneg.mpr oa.1
      have db : 0 ≤ prob ps B1 - prob ps B0 := sub_nonneg.mpr ob.1
      have hw : 0 < p * (1 - p) := mul_pos hp0 hp1
      have hc0 : 0 ≤ (1 - p) * Cov ps A0 B0 :=
        mul_nonneg hp1.le ih0.1
      have hc1 : 0 ≤ p * Cov ps A1 B1 :=
        mul_nonneg hp0.le ih1.1
      have hcross :
          0 ≤ p * (1 - p) *
            ((prob ps A1 - prob ps A0) * (prob ps B1 - prob ps B0)) :=
        mul_nonneg hw.le (mul_nonneg da db)
      have hcov :
          Cov (p :: ps) A B =
            (1 - p) * Cov ps A0 B0 + p * Cov ps A1 B1 +
              p * (1 - p) *
                ((prob ps A1 - prob ps A0) * (prob ps B1 - prob ps B0)) := by
        simp only [Cov, prob, A0, A1, B0, B1]
        ring
      refine ⟨?_, ?_⟩
      · rw [hcov]
        exact add_nonneg (add_nonneg hc0 hc1) hcross
      · constructor
        · intro he
          rw [hcov] at he
          have ez0 : (1 - p) * Cov ps A0 B0 = 0 := by
            linarith
          have ez1 : p * Cov ps A1 B1 = 0 := by
            linarith
          have ezcross :
              p * (1 - p) *
                ((prob ps A1 - prob ps A0) * (prob ps B1 - prob ps B0)) = 0 := by
            linarith
          have e0 : Cov ps A0 B0 = 0 :=
            (mul_eq_zero.mp ez0).resolve_left hp1.ne'
          have e1 : Cov ps A1 B1 = 0 :=
            (mul_eq_zero.mp ez1).resolve_left hp0.ne'
          have s0 := ih0.2.mp e0
          have s1 := ih1.2.mp e1
          have ed :
              (prob ps A1 - prob ps A0) * (prob ps B1 - prob ps B0) = 0 :=
            (mul_eq_zero.mp ezcross).resolve_left hw.ne'
          have es :
              (∀ u : List Bool, u.length = ps.length → A0 u = A1 u) ∨
              (∀ u : List Bool, u.length = ps.length → B0 u = B1 u) := by
            rcases mul_eq_zero.mp ed with ea | eb
            · exact Or.inl (oa.2.mp (sub_eq_zero.mp ea).symm)
            · exact Or.inr (ob.2.mp (sub_eq_zero.mp eb).symm)
          intro j
          rw [List.length_cons]
          cases j with
          | zero =>
              intro h
              rcases es with ea | eb
              · exact (not_influential_zero ps.length A).mpr ea h.1
              · exact (not_influential_zero ps.length B).mpr eb h.2
          | succ j =>
              rw [influential, influential]
              change ¬ ((influential ps.length A0 j ∨ influential ps.length A1 j) ∧
                (influential ps.length B0 j ∨ influential ps.length B1 j))
              rintro ⟨ha', hb'⟩
              rcases ha' with ha0 | ha1 <;> rcases hb' with hb0 | hb1
              · exact s0 j ⟨ha0, hb0⟩
              · rcases es with ea | eb
                · exact s1 j ⟨(influential_congr ps.length A0 A1 ea j).mp ha0, hb1⟩
                · exact s0 j ⟨ha0, (influential_congr ps.length B0 B1 eb j).mpr hb1⟩
              · rcases es with ea | eb
                · exact s0 j ⟨(influential_congr ps.length A0 A1 ea j).mpr ha1, hb0⟩
                · exact s1 j ⟨ha1, (influential_congr ps.length B0 B1 eb j).mp hb0⟩
              · exact s1 j ⟨ha1, hb1⟩
        · intro hs
          have s0 : ∀ j : ℕ,
              ¬ (influential ps.length A0 j ∧ influential ps.length B0 j) := by
            intro j h
            apply hs (j + 1)
            rw [List.length_cons, influential, influential]
            exact ⟨Or.inl h.1, Or.inl h.2⟩
          have s1 : ∀ j : ℕ,
              ¬ (influential ps.length A1 j ∧ influential ps.length B1 j) := by
            intro j h
            apply hs (j + 1)
            rw [List.length_cons, influential, influential]
            exact ⟨Or.inr h.1, Or.inr h.2⟩
          have e0 := ih0.2.mpr s0
          have e1 := ih1.2.mpr s1
          have hhead :
              ¬ (influential (ps.length + 1) A 0 ∧
                influential (ps.length + 1) B 0) := by
            simpa only [List.length_cons] using hs 0
          have ed :
              (prob ps A1 - prob ps A0) * (prob ps B1 - prob ps B0) = 0 := by
            by_cases hA : influential (ps.length + 1) A 0
            · have hB : ¬ influential (ps.length + 1) B 0 :=
                fun h => hhead ⟨hA, h⟩
              have eb : prob ps B0 = prob ps B1 :=
                ob.2.mpr ((not_influential_zero ps.length B).mp hB)
              exact mul_eq_zero.mpr (Or.inr (sub_eq_zero.mpr eb.symm))
            · have ea : prob ps A0 = prob ps A1 :=
                oa.2.mpr ((not_influential_zero ps.length A).mp hA)
              exact mul_eq_zero.mpr (Or.inl (sub_eq_zero.mpr ea.symm))
          rw [hcov, e0, e1, ed]
          ring

end StrongFKG
