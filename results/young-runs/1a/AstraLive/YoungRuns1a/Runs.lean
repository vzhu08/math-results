import AstraLive.YoungRuns1a.RunDefinitions

namespace YoungRuns1a

private def healthy : Option (Fin 3) → List (Fin 3) → Prop
  | _, [] => True
  | prev, a :: tail => (prev = some a ∨ tail.head? = some a) ∧ healthy (some a) tail

private def predecessor (prev : Option (Fin 3)) (l : List (Fin 3)) : ℕ → Option (Fin 3)
  | 0 => prev
  | i + 1 => l[i]?

private theorem healthy_iff_indices (prev : Option (Fin 3)) (l : List (Fin 3)) :
    healthy prev l ↔ ∀ i a, l[i]? = some a →
      predecessor prev l i = some a ∨ l[i + 1]? = some a := by
  induction l generalizing prev with
  | nil => simp [healthy]
  | cons a tail ih =>
    rw [healthy, ih]
    constructor
    · rintro ⟨hfirst, htail⟩ (i | i) b hb
      · simp at hb
        subst b
        simpa [predecessor, List.head?_eq_getElem?] using hfirst
      · have ht := htail i b (by simpa using hb)
        cases i <;> simpa [predecessor] using ht
    · intro h
      refine ⟨?_, fun i b hb => ?_⟩
      · simpa [predecessor, List.head?_eq_getElem?] using h 0 a (by simp)
      · have hs := h (i + 1) b (by simpa using hb)
        cases i <;> simpa [predecessor] using hs

private theorem healthy_iff_noSingleton (l : List (Fin 3)) :
    healthy none l ↔ NoSingleton (fun i : Fin l.length => l[i.val]) := by
  rw [healthy_iff_indices]
  constructor
  · intro h i
    have hn := h i.val l[i.val] (List.getElem?_eq_getElem i.isLt)
    rcases hn with hp | hn
    · rcases hi : i.val with _ | j
      · simp [predecessor, hi] at hp
      · have he : predecessor none l i.val = l[j]? := by rw [hi]; rfl
        rw [he] at hp
        obtain ⟨hj, h⟩ := List.getElem?_eq_some_iff.mp hp
        exact ⟨⟨j, hj⟩, h, Or.inl rfl⟩
    · obtain ⟨hj, h⟩ := List.getElem?_eq_some_iff.mp hn
      exact ⟨⟨i.val + 1, hj⟩, h, Or.inr rfl⟩
  · intro h i a ha
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨j, hj, hp | hn⟩ := h ⟨i, hi⟩
    · change j.val + 1 = i at hp
      have he : predecessor none l i = l[j.val]? := by rw [← hp]; rfl
      exact Or.inl (he.trans (List.getElem?_eq_some_iff.mpr ⟨j.isLt, hj⟩))
    · change i + 1 = j.val at hn
      have he : l[i + 1]? = l[j.val]? := by rw [hn]
      exact Or.inr (he.trans (List.getElem?_eq_some_iff.mpr ⟨j.isLt, hj⟩))

private theorem uniform_cons {a : Fin 3} {tail : List (Fin 3)}
    (h : (a :: tail).IsChain (· = ·)) :
    a :: tail = List.replicate (tail.length + 1) a := by
  induction tail generalizing a with
  | nil => rfl
  | cons b tail ih =>
    obtain ⟨rfl, ht⟩ := List.isChain_cons_cons.mp h
    conv_lhs => rw [ih ht]
    simp only [List.length_cons, List.replicate_succ]

private theorem healthy_replicate (a : Fin 3) (k : ℕ) (tail : List (Fin 3)) :
    healthy (some a) (List.replicate k a ++ tail) ↔ healthy (some a) tail := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, healthy, ih]

private theorem healthy_block {prev : Option (Fin 3)} {a : Fin 3}
    {tail : List (Fin 3)} (hp : prev ≠ some a) (ht : tail.head? ≠ some a) (k : ℕ) :
    healthy prev (List.replicate (k + 1) a ++ tail) ↔
      1 ≤ k ∧ healthy (some a) tail := by
  rw [List.replicate_succ, List.cons_append, healthy, healthy_replicate]
  cases k with
  | zero => simp [hp, ht]
  | succ k => simp [List.replicate_succ]

private def Separate (a b : List (Fin 3)) : Prop :=
  ∃ ha hb, a.getLast ha ≠ b.head hb

private theorem healthy_flatten (prev : Option (Fin 3)) (blocks : List (List (Fin 3)))
    (hblocks : ∀ b ∈ blocks, b ≠ [] ∧ b.IsChain (· = ·))
    (hsep : blocks.IsChain Separate)
    (hprev : ∀ a, blocks.flatten.head? = some a → prev ≠ some a) :
    healthy prev blocks.flatten ↔ ∀ b ∈ blocks, 2 ≤ b.length := by
  induction blocks generalizing prev with
  | nil => simp [healthy]
  | cons b rest ih =>
    have hb := hblocks b List.mem_cons_self
    cases b with
    | nil => exact (hb.1 rfl).elim
    | cons a tail =>
      have hr := uniform_cons hb.2
      have hp : prev ≠ some a := hprev a (by simp [List.flatten_cons])
      have hn : rest.flatten.head? ≠ some a := by
        cases rest with
        | nil => simp
        | cons next more =>
          obtain ⟨h₁, h₂, hs⟩ := (List.isChain_cons_cons.mp hsep).1
          have he : (a :: tail).getLast h₁ = a := by
            have hrep : List.replicate (tail.length + 1) a ≠ [] := by simp
            have heq := congrArg (fun l : List (Fin 3) => l.getLast?) hr
            rw [List.getLast?_eq_some_getLast h₁, List.getLast?_eq_some_getLast hrep,
              List.getLast_replicate] at heq
            exact Option.some.inj heq
          rw [he] at hs
          cases next with
          | nil => exact (h₂ rfl).elim
          | cons c cs => simpa [List.flatten_cons, eq_comm] using hs
      have hh := ih (some a) (fun c hc => hblocks c (List.mem_cons_of_mem _ hc)) hsep.tail
        (fun c hc h => hn (hc.trans h.symm))
      rw [List.flatten_cons, hr, healthy_block hp hn, hh]
      constructor
      · rintro ⟨hl, hrest⟩ c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [List.length_replicate]; omega
        · exact hrest c hc
      · intro h
        have hfirst := h _ List.mem_cons_self
        simp only [List.length_replicate] at hfirst
        exact ⟨by omega, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

@[simp] theorem flatten_maximalRuns (l : List (Fin 3)) :
    (maximalRuns l).flatten = l := List.flatten_splitBy _ _

theorem maximalRuns_constant {l b : List (Fin 3)} (h : b ∈ maximalRuns l) :
    ∃ r k, b = List.replicate (k + 1) r := by
  have hn := List.ne_nil_of_mem_splitBy (r := (· == ·)) h
  have hc := (List.isChain_of_mem_splitBy (r := (· == ·)) h).imp (fun {_ _} h =>
    beq_iff_eq.mp h)
  cases b with
  | nil => exact (hn rfl).elim
  | cons r tail => exact ⟨r, tail.length, uniform_cons hc⟩

/-- The position-wise singleton exclusion is equivalent to requiring every
maximal constant-direction block to have length at least two. -/
theorem noSingleton_iff_maximalRuns (l : List (Fin 3)) :
    NoSingleton (listLetters l rfl) ↔
      ∀ b ∈ maximalRuns l, 2 ≤ b.length := by
  rw [show NoSingleton (listLetters l rfl) ↔ healthy none l from
    (healthy_iff_noSingleton l).symm]
  have h₁ : ∀ b ∈ maximalRuns l, b ≠ [] ∧ b.IsChain (· = ·) := by
    intro b h
    exact ⟨List.ne_nil_of_mem_splitBy (r := (· == ·)) h,
      (List.isChain_of_mem_splitBy (r := (· == ·)) h).imp (fun {_ _} h => beq_iff_eq.mp h)⟩
  have h₂ : (maximalRuns l).IsChain Separate := by
    apply (List.isChain_getLast_head_splitBy (· == ·) l).imp
    rintro _ _ ⟨ha, hb, hne⟩
    exact ⟨ha, hb, fun h => by simp [h] at hne⟩
  simpa only [flatten_maximalRuns] using
    healthy_flatten none (maximalRuns l) h₁ h₂ (fun _ _ => by simp)

/-- The no-singleton rule on words of arbitrary length, including the empty word. -/
def Legal (l : List (Fin 3)) : Prop := NoSingleton (listLetters l rfl)

@[simp] theorem legal_nil : Legal [] := by
  exact (healthy_iff_noSingleton []).mp trivial

@[simp] theorem illegal_single (i : Fin 3) : ¬ Legal [i] := by
  change ¬ NoSingleton (fun j : Fin [i].length => [i][j.val])
  rw [← healthy_iff_noSingleton]
  simp [healthy]

/-- Peel one step from a first run of length at least three, or both steps
from a run of length two. The residual word determines which case applies. -/
theorem legal_pair (i j : Fin 3) (l : List (Fin 3)) :
    Legal (i :: j :: l) ↔ j = i ∧
      (if l.head? = some i then Legal (i :: l) else Legal l) := by
  have he (w : List (Fin 3)) : Legal w ↔ healthy none w :=
    (healthy_iff_noSingleton w).symm
  rw [he, he, he]
  by_cases hj : j = i
  · subst j
    cases l with
    | nil => simp [healthy]
    | cons a l =>
      by_cases ha : a = i
      · simp [ha, healthy]
      · simp [healthy, ha, Ne.symm ha]
  · simp [healthy, hj]

end YoungRuns1a
