import AstraLive.Rule

noncomputable section
open Propelinear
namespace BinaryCube

namespace Link
variable {I : Type}

private def old (x : Vec (Option I)) : Vec I := fun i => x (some i)

private def lift (P : Rule I) : Rule (Option I) where
  p x j := j.map (P.p (old x))
  inj := by
    rintro x (_|i) (_|j) h
    · rfl
    · cases h
    · cases h
    exact congrArg some (P.inj _ _ _ (Option.some.inj h))
  compose := by
    rintro x y (_|i)
    · rfl
    exact congrArg some (P.compose (old x) (old y) i)

variable [DecidableEq I] (D : Link I)

private def parity (x : Vec (Option I)) := x none ^^ x (some D.a)

private def sw (x : Vec (Option I)) : Option I → Option I
  | none => if parity D x then some D.a else none
  | some i => if i = D.a then (if parity D x then none else some D.a)
              else some (D.R.p (old x) i)

private theorem get (x : Vec (Option I)) (i : Option I) :
    (sw D x i).getD D.a = D.R.p (old x) (i.getD D.a) := by
  cases i with
  | none => cases he : parity D x <;> simp [sw,he,D.fixed]
  | some i =>
    by_cases hi : i = D.a
    · subst i
      cases he : parity D x <;> simp [sw,he,D.fixed]
    simp [sw,hi]

private theorem swap_inj (x : Vec (Option I)) (i j : Option I)
    (h : sw D x i = sw D x j) : i = j := by
  have eq := congrArg (fun k : Option I => k.getD D.a) h
  change (sw D x i).getD D.a = (sw D x j).getD D.a at eq
  rw [get,get] at eq
  have he := D.R.inj _ _ _ eq
  cases i <;> cases j
  · rfl
  · rename_i j
    change D.a = j at he
    subst j
    cases hf : parity D x <;> simp [sw,hf] at h
  · rename_i i
    change i = D.a at he
    subst i
    cases hf : parity D x <;> simp [sw,hf] at h
  exact congrArg some he

private theorem bit (a b c d : Bool) :
    ((a ^^ (if a ^^ b then d else c)) ^^ (b ^^ (if a ^^ b then c else d))) =
      ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem add_parity (x y : Vec (Option I)) :
    parity D (mix x (sw D x) y) = (parity D x ^^ parity D y) := by
  have he (a b : Option I) : y (if parity D x then a else b) =
      if parity D x then y a else y b := by split <;> rfl
  change (mix x (sw D x) y none ^^ mix x (sw D x) y (some D.a)) = _
  simp only [mix,sw,ite_true,he]
  exact bit (x none) (x (some D.a)) (y none) (y (some D.a))

private theorem next_map (x y : Vec (Option I)) (j : Option I) :
    sw D (mix x (sw D x) y) j = sw D y (sw D x j) := by
  cases j with
  | none =>
    cases hx : parity D x <;> cases hy : parity D y <;> simp [sw,add_parity,hx,hy]
  | some i =>
    by_cases ha : i = D.a
    · subst i
      cases hx : parity D x <;> cases hy : parity D y <;> simp [sw,add_parity,hx,hy]
    have hi : D.R.p (old x) i ≠ D.a := by
      intro he
      exact ha (D.R.inj _ _ _ (he.trans (D.fixed _).symm))
    simp only [sw,ite_eq_right ha,ite_eq_right hi]
    apply congrArg some
    refine (D.unused _ (mix (old x) (D.R.p (old x)) (old y)) ?_ i).trans (D.R.compose _ _ _)
    intro k hk
    simp [old,mix,sw,hk]

private def twisted : Rule (Option I) := ⟨sw D,swap_inj D,next_map D⟩

/-- Swap the roles after attaching one coordinate at the free endpoint.
The new endpoint is unused on the other side. -/
def extend : Link (Option I) where
  L := twisted D
  R := lift D.L
  sep := by
    intro x h
    change ∀ i, sw D x i = Option.map (D.L.p (old x)) i at h
    have hz : parity D x = false := by
      cases he : parity D x
      · rfl
      have := h none
      simp [sw,he] at this
    have hold : ∀ i, (old x) i = false := by
      apply D.sep
      intro i
      have hh := h (some i)
      by_cases ha : i = D.a
      · subst i
        simp [sw,hz,D.fixed] at hh ⊢
        exact hh.symm
      simp [sw,ha] at hh
      exact hh.symm
    rintro (_|i)
    · have he : x (some D.a) = false := hold D.a
      simpa [parity,he] using hz
    exact hold i
  a := none
  fixed := fun _ => rfl
  unused := by
    intro x y h j
    have he : old x = old y := funext fun i => h (some i) (by simp)
    simp only [lift,he]

end Link
end BinaryCube
