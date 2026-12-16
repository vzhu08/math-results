import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace FreudShooting

private lemma cap_pos : (0 : ℝ) < 1 / 1000 := by norm_num

-- The capped denominator keeps every finite trial continuous.
private noncomputable def y : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun b => b
  | n + 2 => fun b =>
      150 + ((n : ℝ) + 1) / max (y (n+1) b) (1 / 1000) - y n b - y (n+1) b

private lemma y_zero (b : ℝ) : y 0 b = 1 := by rw [y]

private lemma y_one (b : ℝ) : y 1 b = b := by rw [y]

private lemma y_step (n : ℕ) (b : ℝ) :
    y (n+2) b =
      150 + ((n : ℝ) + 1) / max (y (n+1) b) (1 / 1000) - y n b - y (n+1) b := by
  rw [y]

private lemma continuous_y (n : ℕ) : Continuous (y n) := by
  suffices h : Continuous (y n) ∧ Continuous (y (n+1)) from h.1
  induction n with
  | zero =>
    constructor
    · change Continuous (fun _ : ℝ => (1 : ℝ))
      exact continuous_const
    · change Continuous (fun b : ℝ => b)
      exact continuous_id
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hd : Continuous (fun b : ℝ => max (y (n+1) b) (1 / 1000)) :=
      ih.2.max continuous_const
    have hn (b : ℝ) : max (y (n+1) b) (1 / 1000) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le cap_pos (le_max_right _ _))
    have hq : Continuous (fun b : ℝ =>
        ((n : ℝ) + 1) / max (y (n+1) b) (1 / 1000)) :=
      continuous_const.div hd hn
    have he : y (n+2) = fun b =>
        150 + ((n : ℝ) + 1) / max (y (n+1) b) (1 / 1000) - y n b - y (n+1) b :=
      funext (y_step n)
    change Continuous (y (n+2))
    rw [he]
    exact ((continuous_const.add hq).sub ih.1).sub ih.2

-- Before n b records strict positivity at every index below n.
private def Before : ℕ → ℝ → Prop
  | 0 => fun _ => True
  | n + 1 => fun b => Before n b ∧ 0 < y n b

private def Bad (n : ℕ) (b : ℝ) : Prop :=
  Before n b ∧ y n b < 1 / 1000

private lemma before_pos {n : ℕ} {b : ℝ} (h : Before n b) :
    ∀ j : ℕ, j < n → 0 < y j b := by
  revert h
  induction n with
  | zero =>
    intro _ j hj
    exact False.elim (Nat.not_lt_zero j hj)
  | succ n ih =>
    intro h j hj
    change Before n b ∧ 0 < y n b at h
    rcases (show j < n ∨ j = n by omega) with hlt | he
    · exact ih h.1 j hlt
    · rw [he]
      exact h.2

private lemma open_before (n : ℕ) : IsOpen {b : ℝ | Before n b} := by
  induction n with
  | zero =>
    change IsOpen (Set.univ : Set ℝ)
    exact isOpen_univ
  | succ n ih =>
    change IsOpen ({b : ℝ | Before n b} ∩ {b : ℝ | 0 < y n b})
    exact ih.inter (isOpen_lt continuous_const (continuous_y n))

private lemma open_bad (n : ℕ) : IsOpen {b : ℝ | Bad n b} := by
  change IsOpen ({b : ℝ | Before n b} ∩ {b : ℝ | y n b < 1 / 1000})
  exact (open_before n).inter (isOpen_lt (continuous_y n) continuous_const)

private def exits (p : ℕ) : Set ℝ :=
  {b | ∃ n : ℕ, n % 2 = p ∧ Bad n b}

private lemma open_exits (p : ℕ) : IsOpen (exits p) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro b ⟨n, hn, hb⟩
  refine Filter.mem_of_superset ((open_bad n).mem_nhds hb) ?_
  intro c hc
  exact ⟨n, hn, hc⟩

private lemma prev_bound {b : ℝ} (k : ℕ) (hp : Before (k+1) b)
    (hy : 0 < y (k+1) b) : y k b ≤ 150 + (k : ℝ) := by
  cases k with
  | zero =>
    rw [y_zero]
    norm_num
  | succ k =>
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hp0 : 0 < y k b := before_pos hp k (by omega)
    change 0 < y (k+2) b at hy
    rw [y_step] at hy
    rw [Nat.cast_succ]
    change y (k+1) b ≤ 150 + ((k : ℝ) + 1)
    rcases le_total (1 : ℝ) (y (k+1) b) with h | h
    · have hm : 1 ≤ max (y (k+1) b) (1 / 1000) :=
        h.trans (le_max_left _ _)
      have hq : ((k : ℝ) + 1) / max (y (k+1) b) (1 / 1000) ≤ (k : ℝ) + 1 := by
        apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hm)).2
        simpa only [mul_one] using
          (mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith))
      linarith only [hp0, hy, hq]
    · linarith only [h, hk]

-- A small positive entry forces a large successor and a negative entry two steps later.
private lemma jump {b : ℝ} (k : ℕ) (h : Bad (k+1) b) (hy : 0 < y (k+1) b) :
    (1 : ℝ) / 1000 ≤ y (k+2) b ∧ y (k+3) b < 0 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp := prev_bound k h.1 hy
  have hs : y (k+1) b < 1 / 1000 := h.2
  have hlarge : 200 + (k : ℝ) < y (k+2) b := by
    rw [y_step k, max_eq_right hs.le, one_div, div_inv_eq_mul]
    linarith only [hp, hs, hk]
  have hc : (1 : ℝ) / 1000 ≤ y (k+2) b := by linarith only [hlarge, hk]
  have hq : ((k : ℝ) + 1 + 1) / y (k+2) b ≤ 1 := by
    apply (div_le_iff₀ (lt_of_lt_of_le cap_pos hc)).2
    rw [one_mul]
    linarith only [hlarge]
  refine ⟨hc, ?_⟩
  have he : y (k+3) b =
      150 + (((k+1 : ℕ) : ℝ) + 1) / max (y (k+2) b) (1 / 1000) -
        y (k+1) b - y (k+2) b := y_step (k+1) b
  rw [Nat.cast_add, Nat.cast_one, max_eq_left hc] at he
  linarith only [he, hk, hlarge, hy, hq]

private lemma parity_lt {n m : ℕ} {b : ℝ} (hn : Bad n b) (hm : Bad m b)
    (hlt : n < m) : n % 2 = m % 2 := by
  cases n with
  | zero =>
    have hs : y 0 b < 1 / 1000 := hn.2
    rw [y_zero] at hs
    norm_num at hs
  | succ k =>
    have hy : 0 < y (k+1) b := before_pos hm.1 (k+1) hlt
    obtain ⟨hc, hneg⟩ := jump k hn hy
    have hne : m ≠ k+2 := by
      intro he
      subst m
      exact (not_lt_of_ge hc) hm.2
    have hle : m ≤ k+3 := by
      apply le_of_not_gt
      intro hmore
      exact (not_lt_of_ge hneg.le) (before_pos hm.1 (k+3) hmore)
    omega

private lemma bad_parity {n m : ℕ} {b : ℝ} (hn : Bad n b) (hm : Bad m b) :
    n % 2 = m % 2 := by
  rcases lt_trichotomy n m with h | rfl | h
  · exact parity_lt hn hm h
  · rfl
  · exact (parity_lt hm hn h).symm

-- Opposite endpoint parities leave an interior trial outside both open sets.
private lemma between_exits {a b : ℝ} {n m : ℕ} (ha : Bad n a) (hb : Bad m b)
    (hab : a < b) (hd : n % 2 ≠ m % 2) :
    ∃ c : ℝ, a < c ∧ c < b ∧ ∀ i : ℕ, ¬ Bad i c := by
  have hL : a ∈ exits (n % 2) := ⟨n, rfl, ha⟩
  have hR : b ∈ exits (m % 2) := ⟨m, rfl, hb⟩
  by_contra hno
  have hcover : Set.Icc a b ⊆ exits (n % 2) ∪ exits (m % 2) := by
    intro c hc
    by_contra ho
    apply hno
    refine ⟨c, ?_, ?_, ?_⟩
    · apply lt_of_le_of_ne hc.1
      intro e
      subst c
      exact ho (Or.inl hL)
    · apply lt_of_le_of_ne hc.2
      intro e
      subst c
      exact ho (Or.inr hR)
    · intro i hi
      apply ho
      rcases (show i % 2 = n % 2 ∨ i % 2 = m % 2 by omega) with he | he
      · exact Or.inl ⟨i, he, hi⟩
      · exact Or.inr ⟨i, he, hi⟩
  have hconn : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
  obtain ⟨c, hc⟩ := hconn (exits (n % 2)) (exits (m % 2))
    (open_exits _) (open_exits _) hcover
    ⟨a, ⟨le_rfl, hab.le⟩, hL⟩ ⟨b, ⟨hab.le, le_rfl⟩, hR⟩
  simp only [Set.mem_inter_iff, and_assoc] at hc
  obtain ⟨i, hi, hi'⟩ := hc.2.1
  obtain ⟨j, hj, hj'⟩ := hc.2.2
  exact hd (hi.symm.trans ((bad_parity hi' hj').trans hj))

private lemma shoot {a b : ℝ} {n m : ℕ} (ha : Bad n a) (hb : Bad m b)
    (hab : a < b) (hd : n % 2 ≠ m % 2) :
    ∃ x : ℕ → ℝ, x 0 = 1 ∧ a < x 1 ∧ x 1 < b ∧
      (∀ i : ℕ, 0 < x (i+1)) ∧
      ∀ i : ℕ, (i : ℝ) + 1 =
        x (i+1) * (x i + x (i+1) + x (i+2) - 150) := by
  obtain ⟨c, hl, hr, good⟩ := between_exits ha hb hab hd
  have lower (i : ℕ) (hp : Before i c) : (1 : ℝ) / 1000 ≤ y i c :=
    le_of_not_gt (fun h => good i ⟨hp, h⟩)
  have pre (i : ℕ) : Before i c := by
    induction i with
    | zero => exact True.intro
    | succ i ih => exact ⟨ih, lt_of_lt_of_le cap_pos (lower i ih)⟩
  have bound (i : ℕ) : (1 : ℝ) / 1000 ≤ y i c := lower i (pre i)
  have pos (i : ℕ) : 0 < y i c := lt_of_lt_of_le cap_pos (bound i)
  refine ⟨fun i => y i c, y_zero c, ?_, ?_, fun i => pos (i+1), ?_⟩
  · change a < y 1 c
    rw [y_one]
    exact hl
  · change y 1 c < b
    rw [y_one]
    exact hr
  · intro i
    change (i : ℝ) + 1 = y (i+1) c * (y i c + y (i+1) c + y (i+2) c - 150)
    have he := y_step i c
    rw [max_eq_left (bound (i+1))] at he
    have hs : y i c + y (i+1) c + y (i+2) c - 150 =
        ((i : ℝ) + 1) / y (i+1) c := by linarith only [he]
    rw [hs, mul_comm]
    exact (div_mul_cancel₀ _ (ne_of_gt (pos (i+1)))).symm

-- Each rational certificate advances a consecutive pair and its positive prefix.
private def PairAt (b : ℝ) (n : ℕ) (u v : ℝ) : Prop :=
  Before (n+1) b ∧ y n b = u ∧ y (n+1) b = v

private lemma first_pair (b : ℝ) : PairAt b 0 1 b := by
  have h : 0 < y 0 b := by
    rw [y_zero]
    exact zero_lt_one
  exact ⟨⟨True.intro, h⟩, y_zero b, y_one b⟩

private lemma next_pair {b u v : ℝ} {n : ℕ} (h : PairAt b n u v)
    (w : ℝ) (hv : (1 : ℝ) / 1000 ≤ v)
    (hw : 150 + ((n : ℝ) + 1) / v - u - v = w) :
    PairAt b (n+1) v w := by
  obtain ⟨hp, hu, hv'⟩ := h
  have hpos : 0 < y (n+1) b := by
    rw [hv']
    exact lt_of_lt_of_le cap_pos hv
  refine ⟨⟨hp, hpos⟩, hv', ?_⟩
  change y (n+2) b = w
  rw [y_step, hv', hu, max_eq_left hv]
  exact hw

private lemma last_pair {b u v : ℝ} {n : ℕ} (h : PairAt b n u v)
    (hv : v < 1 / 1000) : Bad (n+1) b := by
  refine ⟨h.1, ?_⟩
  rw [h.2.2]
  exact hv

private lemma exit_three : Bad 3 (1/2) := by
  have p1 := next_pair (first_pair (1/2)) (301/2) (by norm_num) (by norm_num)
  have p2 := next_pair p1 (-297/301) (by norm_num) (by norm_num)
  exact last_pair p2 (by norm_num)

private lemma exit_six : Bad 6 (3/2) := by
  have p1 := next_pair (first_pair (3/2)) (889/6) (by norm_num) (by norm_num)
  have p2 := next_pair p1 (925/2667) (by norm_num) (by norm_num)
  have p3 := next_pair p2 (16670553/1644650) (by norm_num) (by norm_num)
  have p4 := next_pair p3 (1438315239823/10280174350) (by norm_num) (by norm_num)
  have p5 := next_pair p4 (-108384052239475/8990442608240357) (by norm_num) (by norm_num)
  exact last_pair p5 (by norm_num)

private lemma exit_five : Bad 5 (297/2) := by
  have p1 := next_pair (first_pair (297/2)) (301/594) (by norm_num) (by norm_num)
  have p2 := next_pair p1 (441631/89397) (by norm_num) (by norm_num)
  have p3 := next_pair p2 (38592622233/265861862) (by norm_num) (by norm_num)
  have p4 := next_pair p3 (-8376572627843/114772379457118) (by norm_num) (by norm_num)
  exact last_pair p4 (by norm_num)

private lemma exit_two : Bad 2 150 := by
  have p1 := next_pair (first_pair 150) (-149/150) (by norm_num) (by norm_num)
  exact last_pair p1 (by norm_num)

theorem three :
    ∀ a b : ℝ,
      ((a = 1/2 ∧ b = 3/2) ∨ (a = 3/2 ∧ b = 297/2) ∨ (a = 297/2 ∧ b = 150)) →
      ∃ x : ℕ → ℝ, x 0 = 1 ∧ a < x 1 ∧ x 1 < b ∧
        (∀ i : ℕ, 0 < x (i+1)) ∧
        ∀ i : ℕ, (i : ℝ) + 1 =
          x (i+1) * (x i + x (i+1) + x (i+2) - 150) := by
  intro a b h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact shoot exit_three exit_six (by norm_num) (by omega)
  · exact shoot exit_six exit_five (by norm_num) (by omega)
  · exact shoot exit_five exit_two (by norm_num) (by omega)

end FreudShooting
