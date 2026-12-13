import Mathlib.Tactic.Ring
import AstraLive.Model

namespace TreeSurvival

noncomputable section
open scoped Classical

universe u

variable {ι : Type u}

private theorem mix_mono {p a b c d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) : mix p a c ≤ mix p b d :=
  add_le_add (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hp1))
    (mul_le_mul_of_nonneg_left hcd hp)

private theorem prob_const (p : ℝ) (xs : List ι) (P : Prop) :
    prob p xs (fun _ => P) = if P then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
      change mix p (prob p xs (fun _ => P)) (prob p xs (fun _ => P)) = _
      rw [ih]
      unfold mix
      ring

private theorem prob_mono {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (xs : List ι) {A B : Event ι} (h : ∀ x, A x → B x) :
    prob p xs A ≤ prob p xs B := by
  induction xs generalizing A B with
  | nil =>
      by_cases ha : A (fun _ => false)
      · simp [prob, ha, h _ ha]
      · by_cases hb : B (fun _ => false) <;> simp [prob, ha, hb]
  | cons i xs ih =>
      simp only [prob]
      apply mix_mono hp hp1
      · apply ih
        exact fun x => h (setBit x i false)
      · apply ih
        exact fun x => h (setBit x i true)

private theorem fixBit_inc {A : Event ι} (hA : Increasing A)
    (i : ι) (b : Bool) : Increasing (fixBit i b A) := by
  intro x y hxy hx
  refine hA (setBit x i b) (setBit y i b) ?_ hx
  intro k
  by_cases hk : k = i
  · simp [setBit, hk]
  · simpa [setBit, hk] using hxy k

private theorem fixBit_imp {A : Event ι} (hA : Increasing A)
    (i : ι) (x : ι → Bool) : fixBit i false A x → fixBit i true A x := by
  refine hA (setBit x i false) (setBit x i true) ?_
  intro k
  by_cases hk : k = i <;> simp [setBit, hk]

-- The difference is the covariance of the two conditional means.
private theorem mix_union {p a b c d : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) :
    mix p (unionBound a c) (unionBound b d) ≤
      unionBound (mix p a b) (mix p c d) := by
  have heq : unionBound (mix p a b) (mix p c d) -
      mix p (unionBound a c) (unionBound b d) =
      p * (1 - p) * (b - a) * (d - c) := by
    unfold unionBound mix
    ring
  apply sub_nonneg.mp
  rw [heq]
  exact mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1))
    (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd)

-- Positive association in the equivalent union-bound form.
theorem prob_or_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (xs : List ι) (A B : Event ι) (hA : Increasing A) (hB : Increasing B) :
    prob p xs (fun x => A x ∨ B x) ≤ unionBound (prob p xs A) (prob p xs B) := by
  induction xs generalizing A B with
  | nil =>
      by_cases ha : A (fun _ => false) <;>
        by_cases hb : B (fun _ => false) <;>
          simp [prob, unionBound, ha, hb]
  | cons i xs ih =>
      have step (b : Bool) := ih (fixBit i b A) (fixBit i b B)
        (fixBit_inc hA i b) (fixBit_inc hB i b)
      have ha := prob_mono hp hp1 xs (fixBit_imp hA i)
      have hb := prob_mono hp hp1 xs (fixBit_imp hB i)
      simp only [prob]
      exact (mix_mono hp hp1 (step false) (step true)).trans
        (mix_union hp hp1 ha hb)

private theorem gate_inc (i : ι) {A : Event ι} (hA : Increasing A) :
    Increasing (gate i A) := by
  intro x y hxy hx
  exact ⟨hxy i hx.1, hA x y hxy hx.2⟩

-- Independence of a sampled bit from an event ignoring that bit.
theorem prob_gate {p : ℝ} {xs : List ι} {i : ι} {A : Event ι}
    (hi : i ∈ xs) (hA : Ignores i A) :
    prob p xs (gate i A) = p * prob p xs A := by
  induction xs generalizing A with
  | nil => simp at hi
  | cons j xs ih =>
      simp only [prob]
      by_cases hij : i = j
      · subst j
        have ha (b : Bool) : fixBit i b A = A := by
          funext x
          apply propext
          refine hA (setBit x i b) x ?_
          intro k hk
          simp [setBit, hk]
        have hf : fixBit i false (gate i A) = (fun _ => False) := by
          funext x
          simp [fixBit, gate, setBit]
        have ht : fixBit i true (gate i A) = A := by
          refine Eq.trans ?_ (ha true)
          funext x
          simp [fixBit, gate, setBit]
        have hzero : prob p xs (fun _ => False) = 0 := by
          simp [prob_const]
        rw [hf, ht, ha false, ha true, hzero]
        unfold mix
        ring
      · have step (b : Bool) :
            prob p xs (fixBit j b (gate i A)) = p * prob p xs (fixBit j b A) := by
          have heq : fixBit j b (gate i A) = gate i (fixBit j b A) := by
            funext x
            simp [fixBit, gate, setBit, hij]
          rw [heq]
          apply ih
          · exact (List.mem_cons.mp hi).resolve_left hij
          · intro x y hxy
            refine hA (setBit x j b) (setBit y j b) ?_
            intro k hk
            simp only [setBit, hxy k hk]
        rw [step false, step true]
        unfold mix
        ring

private theorem survives_inc {n : ℕ} (t : Tree ι n) : Increasing (survives t) := by
  induction t with
  | leaf => exact fun _ _ _ _ => True.intro
  | @fork n i l j r ihl ihr =>
      intro x y hxy hx
      exact Or.imp (gate_inc i ihl x y hxy) (gate_inc j ihr x y hxy) hx

private theorem ignores_of_avoids {n : ℕ} {t : Tree ι n} {i : ι}
    (ht : Avoids i t) : Ignores i (survives t) := by
  induction t with
  | leaf => exact fun _ _ _ => Iff.rfl
  | @fork n j l k r ihl ihr =>
      simp only [Avoids] at ht
      rcases ht with ⟨hj, hk, hl, hr⟩
      intro x y hxy
      simp only [survives, gate]
      rw [hxy j hj, hxy k hk, ihl hl x y hxy, ihr hr x y hxy]

private theorem s_le_one (p : ℝ) (n : ℕ) : s p n ≤ 1 := by
  cases n with
  | zero => simp [s]
  | succ n =>
      rw [s]
      exact sub_le_self _ (sq_nonneg _)

private theorem unionBound_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c)
    (hc : c ≤ 1) : unionBound a b ≤ 1 - (1 - c) ^ 2 := by
  unfold unionBound
  rw [pow_two]
  have h1 : 1 - c ≤ 1 - a := sub_le_sub le_rfl ha
  have h2 : 1 - c ≤ 1 - b := sub_le_sub le_rfl hb
  exact sub_le_sub le_rfl (mul_le_mul h1 h2 (sub_nonneg.mpr hc)
    (sub_nonneg.mpr (ha.trans hc)))

theorem survival_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (xs : List ι) {n : ℕ} (t : Tree ι n) (ht : Good xs t) :
    prob p xs (survives t) ≤ s p n := by
  induction t with
  | leaf =>
      change prob p xs (fun _ => True) ≤ 1
      simp [prob_const]
  | @fork n i l j r ihl ihr =>
      simp only [Good] at ht
      rcases ht with ⟨hi, hj, hil, hjr, gl, gr⟩
      simp only [survives, s]
      refine (prob_or_le hp hp1 xs _ _ (gate_inc i (survives_inc l))
        (gate_inc j (survives_inc r))).trans ?_
      apply unionBound_le
      · rw [prob_gate (p := p) hi (ignores_of_avoids hil)]
        exact mul_le_mul_of_nonneg_left (ihl gl) hp
      · rw [prob_gate (p := p) hj (ignores_of_avoids hjr)]
        exact mul_le_mul_of_nonneg_left (ihr gr) hp
      · exact (mul_le_mul_of_nonneg_left (s_le_one p n) hp).trans
          (by simpa using hp1)

end

end TreeSurvival
