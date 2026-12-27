import AstraLive.Enclosures

namespace LogMoment.Deviation

def Models (r : Rule) (β l c : ℝ) : Prop :=
  r.beta.Holds β ∧ r.shiftTerm.Holds l ∧ r.quad.Holds c

def Represents (n : Node) (y value : ℝ) : Prop :=
  ∃ a b c : ℝ, n.a.Holds a ∧ n.b.Holds b ∧ n.c.Holds c ∧ value = a+y*(b+y*c)

theorem node_rep (r : Rule) (β l c A y : ℝ) (Y : Box) (twin : Bool)
    (hr : Models r β l c) (hA : twinA.Holds A) (hy : Y.Holds y) :
    Represents (node r twin Y) y
      (if twin then A*β*(1 + y*(l+y*c))^2 else 1 + y*(l+y*c)) := by
  obtain ⟨hβ, hl, hc⟩ := hr
  cases twin with
  | false =>
    have h1 : (Box.exactInt 1).Holds 1 := by simpa using Box.int_holds 1
    exact ⟨1, l, c, h1, hl, hc, rfl⟩
  | true =>
    have h2 : (Box.exactInt 2).Holds 2 := by simpa using Box.int_holds 2
    have hf := hA.times hβ
    have hu := hl.plus (hy.times hc)
    refine ⟨A*β, A*β*(2*l), A*β*(2*c+(l+y*c)*(l+y*c)), hf,
      hf.times (h2.times hl), hf.times ((h2.times hc).plus (hu.times hu)), ?_⟩
    simp only [↓reduceIte]
    ring

private def combine (minus : Bool) (x y : ℝ) := if minus then x - y else x + y

private lemma pair_holds (minus : Bool) {a b : Box} {x y : ℝ}
    (hx : a.Holds x) (hy : b.Holds y) : (pair minus a b).Holds (combine minus x y) := by
  cases minus with
  | false => exact hx.plus hy
  | true =>
    change (a.add b.neg).Holds (x - y)
    rw [sub_eq_add_neg]
    exact hx.plus hy.negate

private lemma offset_holds (minus : Bool) :
    (if minus then Box.exactInt 0 else Box.exactInt (-2)).Holds
      (if minus then (0 : ℝ) else -2) := by
  cases minus
  · simpa using Box.int_holds (-2)
  · simpa using Box.int_holds 0

private lemma same_value {b : Box} {x y : ℝ} (hx : b.Holds x) (h : x = y) :
    b.Holds y := h ▸ hx

/-- Factor the common multiplier after evaluating the collected coefficients. -/
private lemma evaluate_identity (a b c y m t e z : ℝ) :
    a+z + y*((b+a*(-m)) + y*((c+a*t) + (b+y*c)*(-m+y*t))) + e*(a+y*(b+y*c)) =
      (a+y*(b+y*c)) * (1+y*(-m+y*t)+e) + z := by ring

theorem evaluate_holds (twin minus : Bool) (left right : Node) (Y T E : Box)
    (u v y m t e : ℝ) (hl : Represents left y u) (hr : Represents right y v)
    (hy : Y.Holds y) (hm : (coefficient twin 1).Holds m)
    (ht : T.Holds t) (he : E.Holds e) :
    let J := 1 + y * (-m + y*t) + e
    (evaluate twin minus left right Y T E).Holds
      (if minus then u*J - v*J else u*J + v*J - 2) := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hl
  obtain ⟨a', b', c', ha', hb', hc', rfl⟩ := hr
  have hA := pair_holds minus ha ha'
  have hB := pair_holds minus hb hb'
  have hC := pair_holds minus hc hc'
  have hu := hB.plus (hy.times hC)
  have hg := hA.plus (hy.times hu)
  have hw := (hC.plus (hA.times ht)).plus (hu.times (hm.negate.plus (hy.times ht)))
  have hd := (hB.plus (hA.times hm.negate)).plus (hy.times hw)
  have h := ((hA.plus (offset_holds minus)).plus (hy.times hd)).plus (he.times hg)
  refine same_value h ?_
  rw [evaluate_identity]
  cases minus <;> simp [combine] <;> ring

end LogMoment.Deviation
