import AstraLive.Digits

namespace SpecialNumbers

def Ordered (s : ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ i, 2 ≤ s*u i ∧ s*u i < s*u (i+1)

def Fits (s : ℤ) (x : ℝ) (u : ℕ → ℤ) : Prop :=
  Ordered s u ∧ ∀ i, phase x (u i) ≤ x

private lemma test_eq (s : ℤ) (x : ℝ) (m j i : ℕ) :
    checkAt s (bits x m) m j i = true ↔
      2 ≤ s*term j i ∧ s*term j i < s*term j (i+1) ∧
      (|term j i| ≤ radius m → Near m x (term j i)) := by
  simp only [checkAt, decide_eq_true_eq, Near]

private lemma always_pass {s : ℤ} {x : ℝ} {j : ℕ} (good : Fits s x (term j)) (m : ℕ) :
    passes s (bits x m) m j = true := by
  apply List.all_eq_true.mpr
  intro i _
  exact (test_eq _ _ _ _ _).mpr ⟨(good.1 i).1, (good.1 i).2,
    fun h => near_of_phase m x _ h (good.2 i)⟩

private lemma rejects {s : ℤ} {x : ℝ} {j : ℕ} (hx : 0 ≤ x) (bad : ¬ Fits s x (term j)) :
    ∃ n, ∀ m ≥ n, passes s (bits x m) m j ≠ true := by
  by_cases h : Ordered s (term j)
  · have h' : ¬∀ i, phase x (term j i) ≤ x := fun hv => bad ⟨h, hv⟩
    obtain ⟨i, hi⟩ := not_forall.mp h'
    obtain ⟨n, hn⟩ := not_near_of_bad x hx _ (lt_of_not_ge hi)
    refine ⟨max n i, ?_⟩
    intro m hm pass
    obtain ⟨hsmall, hfail⟩ := hn m ((le_max_left _ _).trans hm)
    have hat := List.all_eq_true.mp pass i (List.mem_range.mpr (by omega))
    exact hfail (((test_eq _ _ _ _ _).mp hat).2.2 hsmall)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    refine ⟨i, ?_⟩
    intro m hm pass
    have hat := List.all_eq_true.mp pass i (List.mem_range.mpr (by omega))
    have hb := (test_eq _ _ _ _ _).mp hat
    exact hi ⟨hb.1, hb.2.1⟩

private lemma first_le {s X : ℤ} {m j : ℕ} (h : passes s X m j = true) :
    stage s X m ≤ j := by
  unfold stage
  let p := passes s X m
  by_cases hj : j ≤ m
  · have has : ((List.range (j+1)).find? p).isSome := by
      exact List.find?_isSome.mpr ⟨j, List.mem_range.mpr (by omega), h⟩
    have he : List.range (m+1) = List.range (j+1) ++ (List.range (m+1)).drop (j+1) := by
      simpa only [List.take_range, min_eq_left (Nat.succ_le_succ hj)] using
        (List.take_append_drop (j+1) (List.range (m+1))).symm
    change ((List.range (m+1)).find? p).getD (m+1) ≤ _
    rw [he, List.find?_append]
    cases hf : (List.range (j+1)).find? p with
    | none => simp [hf] at has
    | some k =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      exact Nat.le_of_lt_succ hk
  · cases hf : (List.range (m+1)).find? (passes s X m) with
    | none => exact Nat.succ_le_of_lt (lt_of_not_ge hj)
    | some k =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      change k ≤ j
      omega

/-- At late stages the fallback exceeds a fixed bound, hence a real
    success among finitely many codes is required. -/
theorem bounded_iff (s : ℤ) (x : ℝ) (hx : 0 ≤ x) :
    BoundedDigits s x ↔ ∃ j, Fits s x (term j) := by
  constructor
  · rintro ⟨b, hb⟩
    by_contra h
    have hfail (j : ℕ) := rejects (s := s) (j := j) hx (fun hj => h ⟨j, hj⟩)
    choose N hn using hfail
    let m := max b ((Finset.range (b+1)).sup N)
    have bound := hb m
    unfold stage at bound
    cases hf : (List.range (m+1)).find? (passes s (bits x m) m) with
    | none =>
      rw [hf] at bound
      exact (Nat.not_succ_le_self m) (le_trans bound (le_max_left _ _))
    | some j =>
      rw [hf] at bound
      change j ≤ b at bound
      have hj : N j ≤ m := (Finset.le_sup (f := N)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le bound))).trans (le_max_right _ _)
      exact hn j m hj (List.find?_some hf)
  · rintro ⟨j, hj⟩
    exact ⟨j, fun m => first_le (always_pass hj m)⟩

end SpecialNumbers
