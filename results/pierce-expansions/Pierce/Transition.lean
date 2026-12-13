module

/- The exceptional-pair argument for a six-node Pierce block.
   This module needs only Lean core. All integer row maps are explicit. -/
@[expose] public section
namespace Pierce

abbrev Row := Fin 6 → Int

def ZeroSum (x : Row) : Prop :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 0

inductive Label
  | l03 | l12 | l23 | l14
  deriving DecidableEq, Repr

open Label

def left : Label → Row → Int
  | l03, x => x 0 + x 3
  | l12, x => x 1 + x 2
  | l23, x => x 2 + x 3
  | l14, x => x 1 + x 4

def right : Label → Row → Int
  | l03, x => x 1 + x 4
  | l12, x => x 2 + x 3
  | l23, x => x 3 + x 4
  | l14, x => x 2 + x 5

def height : Label → Nat
  | l03 => 0
  | l12 => 2
  | l23 => 1
  | l14 => 3

/-- All two-coordinate projections of the relation plane are nonsingular. -/
def Separated (x y : Row) : Prop :=
  ∀ i j, i ≠ j → x i * y j ≠ x j * y i

/-- x and y can be the consecutive integer cofactor rows, supported on
sites 0 to 4 and 1 to 5 respectively. Only the stated data are used. -/
def Adjacent (a b : Label) : Prop :=
  ∃ x y : Row, Separated x y ∧ left a x = 0 ∧ right b y = 0

/-- The four quantities in (8), plus one coordinate, recover a sum-zero row.
This is the injection used in counting the two proportional blocks. -/
def Recover (a b : Label) : Prop :=
  ∃ i : Fin 6, ∀ x y : Row, ZeroSum x → ZeroSum y →
    x 5 = y 5 → left a x = left a y → x 0 = y 0 → right b x = right b y →
    x i = y i → x = y

theorem no_equal_pair {x y : Row} (h : Separated x y) {i j : Fin 6}
    (hij : i ≠ j) (hx : x i + x j = 0) (hy : y i + y j = 0) : False := by
  apply h i j hij
  have hx' : x i = -x j := by omega
  have hy' : y i = -y j := by omega
  rw [hx', hy', Int.neg_mul, Int.mul_neg]

theorem row_eq (x y : Row) (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) :
    x = y := by
  funext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5

/-- Every admissible transition either admits the two-block count or
strictly lowers the rank in the chain 14, 12, 23, 03. -/
theorem transition (a b : Label) (h : Adjacent a b) :
    Recover a b ∨ height b < height a := by
  cases a <;> cases b
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · right
    decide
  · left
    refine ⟨3, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · right
    decide
  · obtain ⟨x, y, hs, hl, hr⟩ := h
    exact (no_equal_pair hs (i := 2) (j := 3) (by decide) hl hr).elim
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · obtain ⟨x, y, hs, hl, hr⟩ := h
    exact (no_equal_pair hs (i := 1) (j := 4) (by decide) hl hr).elim
  · right
    decide
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega
  · left
    refine ⟨1, ?_⟩
    intro x y hx hy h5 hl h0 hr hi
    simp only [ZeroSum, left, right] at hx hy hl hr
    apply row_eq <;> omega

theorem five_starts (a b c d e : Label)
    (hab : Adjacent a b) (hbc : Adjacent b c) (hcd : Adjacent c d)
    (hde : Adjacent d e) :
    Recover a b ∨ Recover b c ∨ Recover c d ∨ Recover d e := by
  have h : height a ≤ 3 := by cases a <;> decide
  rcases transition a b hab with h₁ | h₁
  · exact .inl h₁
  rcases transition b c hbc with h₂ | h₂
  · exact .inr (.inl h₂)
  rcases transition c d hcd with h₃ | h₃
  · exact .inr (.inr (.inl h₃))
  rcases transition d e hde with h₄ | h₄
  · exact .inr (.inr (.inr h₄))
  omega

end Pierce
