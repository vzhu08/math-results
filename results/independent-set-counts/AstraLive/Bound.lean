import AstraLive.Reach

/-! The available weight at a node covers its possible endings and the
budgets at its children. The induction terminates because T grows strictly. -/

open Finset
namespace Spine.State

private def Fits (k N : ℕ) (A : Finset ℕ) (c : ℚ) : Prop :=
  (2:ℚ)^k * A.card ≤ (22*N : ℚ)*c

variable {k N : ℕ} {A B : Finset ℕ} {c d : ℚ}

private theorem Fits.weaken (h : Fits k N A c) (hle : c ≤ d) : Fits k N A d :=
  le_trans h (mul_le_mul_of_nonneg_left hle (by positivity))

private theorem Fits.cover (h : Fits k N B c) (hs : A ⊆ B) : Fits k N A c :=
  le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by positivity)) h

private theorem Fits.join (h : Fits k N A c) (g : Fits k N B d) :
    Fits k N (A ∪ B) (c+d) := by
  unfold Fits at *
  have hu : ((A ∪ B).card:ℚ) ≤ (A.card:ℚ) + B.card := by
    exact_mod_cast card_union_le A B
  rw [mul_add]
  apply le_trans _ (add_le_add h g)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem Fits.joinScaled {v : ℚ}
    (h : Fits k N A (v*c)) (g : Fits k N B (v*d)) :
    Fits k N (A ∪ B) (v*(c+d)) := by
  rw [mul_add]
  exact h.join g

private theorem family {I : Finset ℕ} {F : ℕ → Finset ℕ} {f : ℕ → ℚ} {v : ℚ}
    (h : ∀ i, Fits k N (F i) (v * f i)) :
    Fits k N (I.biUnion F) (v * ∑ i ∈ I, f i) := by
  have hu : ((I.biUnion F).card:ℚ) ≤ ∑ i ∈ I, ((F i).card:ℚ) := by
    exact_mod_cast (card_biUnion_le (s := I) (t := F))
  unfold Fits at *
  apply le_trans (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℚ) ≤ 2^k))
  simp only [mul_sum]
  exact sum_le_sum (fun i _ ↦ h i)

variable {s : State}

private theorem endings (h : s.Ready) (k N : ℕ) : Fits k N (stops k N s) (4*s.mass) := by
  have aux {q : State} (hq : q.Sound) : Fits k N (terminal k N q) q.mass :=
    terminal_bound hq k N
  exact ((aux h.toSound).join ((aux h.toSound.bare).join
    (aux h.toSound.bare.bare))).weaken (stops_le h.toValid)

private theorem induction_step (h : s.Ready)
    (ih : ∀ q : State, q.Ready → s.p.1 < q.p.1 → Fits k N (reach k N q) (4000*q.mass)) :
    Fits k N (reach k N s) (4000*s.mass) := by
  have h1 := h.toValid.inc 0 0
  have h2 := h1.trans ((h.toValid.put 0 0).inc 0 0)
  have ht := ih s.triple h.triple (h2.trans (((h.toValid.put 0 0).put 0 0).inc 0 0))
  have hu (i : ℕ) : Fits k N (branches k N s i)
      (4000*((s.single i).mass + ((s.short i).mass + (s.long i).mass))) := by
    have ha := ih _ (h.single i) (h.toValid.inc (i+1) 1)
    have hb := ih _ (h.short i) (h1.trans ((h.toValid.put 0 0).inc (i+1) 0))
    have hc := ih _ (h.long i) (h2.trans (((h.toValid.put 0 0).put 0 0).inc (i+1) 0))
    exact ha.joinScaled (hb.joinScaled hc)
  have hd := ht.joinScaled (family (I := range (4+N)) hu)
  refine (((endings h k N).join hd).cover (split h.toValid k N)).weaken ?_
  linarith only [contraction h.toValid N]

private theorem bound (k N r : ℕ) (h : s.Ready) (hr : N < s.p.1+r) :
    Fits k N (reach k N s) (4000*s.mass) := by
  classical
  induction r generalizing s with
  | zero =>
    have he : reach k N s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro m hm
      obtain ⟨_, hel, l, rfl⟩ := mem_filter.mp hm
      have hle := (walk_ge s.p l).trans hel.1
      omega
    unfold Fits
    rw [he, card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) s.mass_nonneg)
  | succ r ih =>
    apply induction_step h
    intro q hq hi
    exact ih hq (by omega)

theorem interior (k N : ℕ) :
    2^k * (reach k N initial).card ≤ 4000*N := by
  have hu := bound k N N initial_ready (by simp [initial])
  unfold Fits at hu
  have h0 : initial.mass = 1/22 := by norm_num [initial, mass, L]
  rw [h0] at hu
  have ha : (2:ℚ)^k * (reach k N initial).card ≤ 4000*N := by linarith
  exact_mod_cast ha

end Spine.State
