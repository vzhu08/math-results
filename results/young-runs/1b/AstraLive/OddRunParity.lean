import AstraLive.OddRunTableaux

namespace YoungRuns

def before (prev : Option Row) (l : List Row) : ℕ → Option Row
  | 0 => prev
  | i+1 => l[i]?

def block (l : List Row) (s : ℕ) (r : Row) (n : ℕ) : Prop :=
  (∀ i < n, l[s+i]? = some r) ∧ l[s+n]? ≠ some r

def legalFrom (prev : Option Row) (l : List Row) : Prop :=
  ∀ s r n, before prev l s ≠ some r → block l s r (n+1) → Odd (n+1)

/-- All maximal runs in a list have odd length. -/
def OddLegal (l : List Row) := legalFrom none l

private theorem block_cons (a : Row) (l : List Row) (s : ℕ) (r : Row) (n : ℕ) :
    block (a::l) (s+1) r n ↔ block l s r n := by
  simp only [block, Nat.succ_add, List.getElem?_cons_succ]

private theorem initial_block (a : Row) (l : List Row) (r : Row) (n : ℕ) :
    block (a::l) 0 r (n+1) ↔ a = r ∧ block l 0 r n := by
  simp only [block, Nat.zero_add, List.getElem?_cons_succ]
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨by simpa using h 0 (by omega),
      (fun i hi => by simpa using h (i+1) (by omega)), hn⟩
  · rintro ⟨rfl, h, hn⟩
    refine ⟨?_, hn⟩
    rintro (_|i) hi
    · simp
    · simpa using h i (by omega)

private theorem legal_cons (prev : Option Row) (a : Row) (l : List Row) :
    legalFrom prev (a::l) ↔
      (prev ≠ some a → ∀ n, block l 0 a n → Odd (n+1)) ∧ legalFrom (some a) l := by
  have he (s : ℕ) : before prev (a::l) (s+1) = before (some a) l s := by
    cases s <;> simp [before]
  constructor
  · intro h
    refine ⟨fun hp n hn => h 0 a n hp ((initial_block ..).mpr ⟨rfl, hn⟩), ?_⟩
    exact fun s r n hp hn =>
      h (s+1) r n (by rwa [he]) ((block_cons ..).mpr hn)
  · rintro ⟨h, ht⟩ (_|s) r n hp hn
    · obtain ⟨rfl, hn⟩ := (initial_block ..).mp hn
      exact h hp n hn
    · exact ht s r n (by rwa [← he]) ((block_cons ..).mp hn)

private theorem separated (a : Row) (l : List Row) (h : l.head? ≠ some a) :
    legalFrom (some a) l ↔ OddLegal l := by
  cases l with
  | nil =>
    have hz (p) : legalFrom p [] := by
      intro s r n _ hn
      simpa using hn.1 0 (Nat.succ_pos _)
    exact iff_of_true (hz _) (hz _)
  | cons b l =>
    have ha : a ≠ b := by intro he; exact h (by simp [he])
    simp [OddLegal, legal_cons, ha]

@[simp] theorem oddLegal_nil : OddLegal [] := by
  intro s r n _ hn
  simpa using hn.1 0 (Nat.succ_pos _)

/-- A switch closes a singleton. -/
theorem oddLegal_switch (a : Row) (l : List Row) (h : l.head? ≠ some a) :
    OddLegal (a::l) ↔ OddLegal l := by
  rw [OddLegal, legal_cons, separated a l h]
  refine and_iff_right ?_
  rintro _ (_|n) hn
  · exact ⟨0, rfl⟩
  · apply (h _).elim
    simpa [List.head?_eq_getElem?] using hn.1 0 (Nat.succ_pos _)

/-- An equal pair can be removed exactly when the remaining word starts
in the same direction. This also excludes a terminal pair of length two. -/
theorem oddLegal_pair (a : Row) (l : List Row) :
    OddLegal (a::a::l) ↔ l.head? = some a ∧ OddLegal l := by
  by_cases hl : l.head? = some a
  · cases l with
    | nil => simp at hl
    | cons b l =>
      simp only [List.head?_cons, Option.some.injEq] at hl
      subst b
      simp only [OddLegal, legal_cons, ne_eq, not_true_eq_false, false_implies, true_implies, true_and,
        reduceCtorEq, not_false_eq_true, List.head?_cons]
      constructor
      · rintro ⟨h, ht⟩
        refine ⟨fun n hn => ?_, ht⟩
        have hp := h (n+2) ((initial_block ..).mpr
          ⟨rfl, (initial_block ..).mpr ⟨rfl, hn⟩⟩)
        rw [Nat.odd_iff] at hp ⊢
        omega
      · rintro ⟨h, ht⟩
        refine ⟨?_, ht⟩
        rintro (_|(_|n)) hn
        · exact ⟨0, rfl⟩
        · have hz := ((initial_block ..).mp hn).2.2
          simp at hz
        · have hp := h n ((initial_block ..).mp ((initial_block ..).mp hn).2).2
          rw [Nat.odd_iff] at hp ⊢
          omega
  · simp only [hl, false_and, iff_false]
    intro h
    have hb : block l 0 a 0 := by simpa [block, List.head?_eq_getElem?] using hl
    have hp := ((legal_cons ..).mp h).1 (by simp) 1 ((initial_block ..).mpr ⟨rfl, hb⟩)
    rw [Nat.odd_iff] at hp
    omega

private theorem ofFn_letter {n : ℕ} (w : Label n → Row) (i : ℕ) (a : Row) :
    (List.ofFn w)[i]? = some a ↔ ∃ k : Label n, k.val = i ∧ w k = a := by
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨hi, he⟩
    exact ⟨⟨i, by simpa using hi⟩, rfl, by simpa using he⟩
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨by simp, by simp⟩

theorem oddLegal_iff_oddRuns {n : ℕ} (w : Label n → Row) :
    OddLegal (List.ofFn w) ↔ OddRuns w := by
  constructor
  · rintro h r s (_|m) ⟨hlen, hend, inside, left, right⟩
    · omega
    apply h s r m
    · cases s with
      | zero => simp [before]
      | succ j =>
        intro he
        obtain ⟨k, hk, he⟩ := (ofFn_letter w j r).mp he
        exact left k (by omega) he
    · constructor
      · intro i hi
        let k : Label n := ⟨s+i, by omega⟩
        exact (ofFn_letter ..).mpr ⟨k, rfl, inside k (by simp [k]) (by simp [k, hi])⟩
      · intro he
        obtain ⟨k, hk, he⟩ := (ofFn_letter ..).mp he
        exact right k hk he
  · intro h s r m hp hn
    apply h r s (m+1)
    refine ⟨Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
    · obtain ⟨k, hk, _⟩ := (ofFn_letter ..).mp (hn.1 m (by omega))
      omega
    · intro k h₁ h₂
      obtain ⟨j, hj, he⟩ := (ofFn_letter ..).mp (hn.1 (k.val-s) (by omega))
      rwa [show k = j from Fin.ext (by omega)]
    · intro k hk he
      apply hp
      rw [← hk]
      exact (ofFn_letter ..).mpr ⟨k, rfl, he⟩
    · exact fun k hk he => hn.2 ((ofFn_letter ..).mpr ⟨k, hk, he⟩)

end YoungRuns
