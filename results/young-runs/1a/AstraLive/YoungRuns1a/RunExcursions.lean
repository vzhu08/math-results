import AstraLive.YoungRuns1a.Runs
import AstraLive.YoungRuns1a.Walks

namespace YoungRuns1a

private theorem listLetters_congr {m : ℕ} {l₁ l₂ : List (Fin 3)} (h : l₁ = l₂)
    (h₁ : l₁.length = m) (h₂ : l₂.length = m) :
    listLetters l₁ h₁ = listLetters l₂ h₂ := by subst l₂; rfl

@[simp] theorem listLetters_ofFn {m : ℕ} (w : Fin m → Fin 3) :
    listLetters (List.ofFn w) List.length_ofFn = w := by
  funext i
  simp [listLetters]

@[simp] theorem ofFn_listLetters {m : ℕ} (l : List (Fin 3)) (hl : l.length = m) :
    List.ofFn (listLetters l hl) = l := by
  subst m
  exact List.ofFn_getElem

private theorem long_iff_noSingleton {m : ℕ} (l : List (Fin 3)) (hl : l.length = m) :
    (∀ b ∈ maximalRuns l, 2 ≤ b.length) ↔ NoSingleton (listLetters l hl) := by
  subst m
  exact (noSingleton_iff_maximalRuns l).symm

def RunExcursion.expand {n : ℕ} (R : RunExcursion n) : Excursion n where
  letters := listLetters R.blocks.flatten R.length_eq
  stays := R.stays
  returns := R.returns
  runs := (long_iff_noSingleton R.blocks.flatten R.length_eq).mp (by
    rw [R.maximal]
    exact R.long)

private theorem Excursion.ext_letters {n : ℕ} {E₁ E₂ : Excursion n}
    (h : E₁.letters = E₂.letters) : E₁ = E₂ := by
  cases E₁; cases E₂; cases h; rfl

def Excursion.compress {n : ℕ} (E : Excursion n) : RunExcursion n := by
  let l := List.ofFn E.letters
  let blocks := maximalRuns l
  have hflat : blocks.flatten = l := flatten_maximalRuns l
  have hlen : blocks.flatten.length = 3 * n := by rw [hflat, List.length_ofFn]
  have hletters : listLetters blocks.flatten hlen = E.letters :=
    (listLetters_congr hflat hlen List.length_ofFn).trans (listLetters_ofFn _)
  exact {
    blocks := blocks
    length_eq := hlen
    maximal := congrArg maximalRuns hflat
    long := (long_iff_noSingleton l List.length_ofFn).mpr (by
      simpa only [l, listLetters_ofFn] using E.runs)
    stays := fun k => by rw [hletters]; exact E.stays k
    returns := by rw [hletters]; exact E.returns }

def excursionRunEquiv (n : ℕ) : Excursion n ≃ RunExcursion n where
  toFun := Excursion.compress
  invFun := RunExcursion.expand
  left_inv E := by
    apply Excursion.ext_letters
    exact (listLetters_congr (flatten_maximalRuns _) E.compress.length_eq List.length_ofFn).trans
      (listLetters_ofFn _)
  right_inv R := by
    apply RunExcursion.ext
    change maximalRuns (List.ofFn (listLetters R.blocks.flatten R.length_eq)) = R.blocks
    rw [ofFn_listLetters, R.maximal]

theorem G_eq_card_runExcursion (n : ℕ) : G n = Nat.card (RunExcursion n) :=
  (G_eq_card_excursion n).trans (Nat.card_congr (excursionRunEquiv n))

/-- A block of identical directions has the displacement of one straight run. -/
theorem position_uniform {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (a k : ℕ)
    (hm : a + k ≤ m) (h : ∀ i : Fin m, a ≤ i.val → i.val < a + k → w i = r) :
    position w (a + k) = position w a + displacement r k := by
  induction k with
  | zero => simp [displacement]
  | succ k ih =>
    let i : Fin m := ⟨a + k, by omega⟩
    have hstep := position_succ w i
    change position w (a + k + 1) = position w (a + k) + step (w i) at hstep
    have hr := h i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hpos := ih (by omega) (fun j h₁ h₂ => h j h₁ (by omega))
    have hd : displacement r (k + 1) = displacement r k + step r := by
      apply Prod.ext <;> simp [displacement, Nat.cast_succ, add_mul]
    rw [Nat.add_assoc] at hstep
    rw [hstep, hr, hpos, hd, add_assoc]

theorem uniform_run_quadrant {m : ℕ} (w : Fin m → Fin 3) (r : Fin 3) (a k : ℕ)
    (hm : a + k ≤ m) (h : ∀ i : Fin m, a ≤ i.val → i.val < a + k → w i = r)
    (h₀ : Quadrant (position w a)) (hk : Quadrant (position w (a + k))) :
    ∀ t ≤ k, Quadrant (position w (a + t)) := by
  intro t ht
  rw [position_uniform w r a k hm h] at hk
  rw [position_uniform w r a t (by omega) (fun i h₁ h₂ => h i h₁ (by omega))]
  exact straight_run ht h₀ hk

private theorem split_at_position (bs : List (List (Fin 3))) (hbs : bs ≠ []) (k : ℕ)
    (hk : k ≤ bs.flatten.length) :
    ∃ before b after, bs = before ++ b :: after ∧
      before.flatten.length ≤ k ∧ k ≤ before.flatten.length + b.length := by
  induction bs generalizing k with
  | nil => exact (hbs rfl).elim
  | cons b rest ih =>
    by_cases hb : k ≤ b.length
    · exact ⟨[], b, rest, rfl, Nat.zero_le _, by simpa using hb⟩
    · simp only [List.flatten_cons, List.length_append] at hk
      have hr : rest ≠ [] := by
        intro he
        simp [he] at hk
        exact hb hk
      obtain ⟨before, c, after, he, hl, hh⟩ := ih hr (k - b.length) (by omega)
      exact ⟨b :: before, c, after, congrArg (b :: ·) he, by
        simp only [List.flatten_cons, List.length_append]; omega, by
        simp only [List.flatten_cons, List.length_append]; omega⟩

private theorem position_after_end {m : ℕ} (w : Fin m → Fin 3) (k : ℕ) (hk : m ≤ k) :
    position w k = position w m := by
  have hrow (r : Fin 3) : prefixCount w r k = (rowSet w r).card := by
    have hlt (i : Fin m) (_ : i ∈ rowSet w r) : i.val < k := lt_of_lt_of_le i.isLt hk
    simp [prefixCount, prefixSet, Finset.filter_true_of_mem hlt]
  simp only [position, hrow, prefixCount_end]

/-- Testing the endpoints of the maximal runs is equivalent to testing every
unit-step position. This includes the empty walk. -/
theorem maximalRun_endpoints (l : List (Fin 3)) :
    (∀ k, Quadrant (position (listLetters l rfl) k)) ↔
      ∀ before b after, maximalRuns l = before ++ b :: after →
        Quadrant (position (listLetters l rfl) before.flatten.length) ∧
        Quadrant (position (listLetters l rfl) (before.flatten.length + b.length)) := by
  constructor
  · intro h before b _ _
    exact ⟨h before.flatten.length, h (before.flatten.length + b.length)⟩
  · intro h k
    suffices hs : ∀ j ≤ l.length, Quadrant (position (listLetters l rfl) j) by
      by_cases hk : k ≤ l.length
      · exact hs k hk
      · rw [position_after_end _ _ (by omega)]
        exact hs _ le_rfl
    intro j hj
    by_cases he : maximalRuns l = []
    · have hel : l = [] := by rw [← flatten_maximalRuns l, he]; rfl
      subst l
      have hz : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      simp [Quadrant]
    · obtain ⟨before, b, after, hsplit, hlo, hhi⟩ :=
        split_at_position (maximalRuns l) he j (by simpa using hj)
      have hflat : l = before.flatten ++ (b ++ after.flatten) := by
        rw [← flatten_maximalRuns l, hsplit, List.flatten_append, List.flatten_cons]
      have hlen : l.length = before.flatten.length + b.length + after.flatten.length := by
        simpa only [List.length_append, add_assoc] using congrArg List.length hflat
      have hb : b ∈ maximalRuns l := by
        rw [hsplit]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨r, k, hr⟩ := maximalRuns_constant hb
      have hunif (i : Fin l.length) (hi : before.flatten.length ≤ i.val)
          (hi' : i.val < before.flatten.length + b.length) : listLetters l rfl i = r := by
        apply Option.some.inj
        change some (l[i.val]'(i.isLt)) = some r
        have hget := congrArg (fun l' : List (Fin 3) => l'[i.val]?) hflat
        rw [← List.getElem?_eq_getElem i.isLt, hget, List.getElem?_append_right hi,
          List.getElem?_append_left (by omega : i.val - before.flatten.length < b.length), hr]
        have hk : i.val - before.flatten.length < k + 1 := by
          have hh := congrArg List.length hr
          simp only [List.length_replicate] at hh
          omega
        rw [List.getElem?_replicate, ite_eq_left hk]
      obtain ⟨h₀, h₁⟩ := h before b after hsplit
      have hf := uniform_run_quadrant _ r _ _ (by omega) hunif h₀ h₁
        (j - before.flatten.length) (by omega)
      rwa [Nat.add_sub_of_le hlo] at hf

end YoungRuns1a
