import AstraLive.Boxes

namespace LogMoment.Deviation

def shift : Box := ⟨38630000000000000,38630000000000000⟩
def logTwo : Box := ⟨69314718055994530,69314718055994532⟩
def logTen : Box := ⟨230258509299404000,230258509299405000⟩
def twinA : Box := ⟨132032363169373914,132032363169373915⟩
def ordinary : Box := ⟨75739000000000000,75739000000000000⟩
def original : Box :=
  (Box.mk 401560000000000000 401560000000000000).mul (logTen.mul logTen).inv

def decade (i : ℕ) : Box :=
  ⟨i * logTen.lo + shift.lo, ((i:ℤ)+1) * logTen.hi + shift.hi⟩

def power (a : Box) : ℕ → Box
  | 0 => Box.exactInt 1
  | j+1 => (power a j).mul a

def mom : ℕ → Box
  | 0 => Box.exactInt 1
  | j+1 =>
    let a := (Box.exactInt 2).mul (power (logTwo.add shift.neg) (j+1))
    let b := (Box.exactInt ((j:ℤ)+1)).mul (mom j)
    (a.add (power shift.neg (j+1)).neg).add b.neg

def coefficient (twin : Bool) (j : ℕ) : Box :=
  if twin then (Box.exactInt ((j:ℤ)+1)).mul (mom j) else mom j

def tailBox (twin : Bool) (y : Box) : Box :=
  let a := coefficient twin
  let z := y.neg
  let f := (a 5).add (z.mul (a 6))
  let g := (a 4).add (z.mul f)
  let h := (a 3).add (z.mul g)
  (a 2).add (z.mul h)

def remainder (twin : Bool) (i : ℕ) : Box :=
  let t := Box.mk (-400000000) 400000000
  if twin then t.add ((Box.mk (-80000000000000000) 0).mul
    (Box.exactInt ((10:ℤ)^i)).inv) else t

structure Rule where
  beta : Box
  shiftTerm : Box
  quad : Box

def orig : Rule :=
  ⟨original, (Box.mk 38489838896814000 38489838896815000).add shift.neg, Box.exactInt 0⟩
def march : Rule :=
  ⟨ordinary, (Box.mk 38213916120466000 38213916120467000).add shift.neg, Box.exactInt 0⟩
def rev : Rule :=
  ⟨ordinary, (Box.mk 38526240079064000 38526240079065000).add shift.neg, Box.exactInt 0⟩
def short : Rule :=
  ⟨ordinary, (Box.mk 38400000000000000 38400000000000000).add shift.neg, Box.exactInt 0⟩
def corr : Rule :=
  ⟨ordinary, Box.exactInt 0, Box.mk (-5200000000000000) (-5200000000000000)⟩

structure Node where
  a : Box
  b : Box
  c : Box

def node (rule : Rule) (twin : Bool) (y : Box) : Node :=
  let l := rule.shiftTerm
  let c := rule.quad
  let u := l.add (y.mul c)
  let f := twinA.mul rule.beta
  if twin then
    ⟨f, f.mul ((Box.exactInt 2).mul l), f.mul (((Box.exactInt 2).mul c).add (u.mul u))⟩
  else ⟨Box.exactInt 1, l, c⟩

def pair (minus : Bool) (x y : Box) := x.add (if minus then y.neg else y)

def evaluate (twin minus : Bool) (left right : Node) (y tail err : Box) : Box :=
  let a := pair minus left.a right.a
  let b := pair minus left.b right.b
  let c := pair minus left.c right.c
  let m := (coefficient twin 1).neg
  let u := b.add (y.mul c)
  let g := a.add (y.mul u)
  let w := (c.add (a.mul tail)).add (u.mul (m.add (y.mul tail)))
  let d := (b.add (a.mul m)).add (y.mul w)
  let adj := if minus then Box.exactInt 0 else Box.exactInt (-2)
  ((a.add adj).add (y.mul d)).add (err.mul g)

def row (r s : Rule) (twin : Bool) (i : ℕ) : Box × Box :=
  let y := (decade i).inv
  let l := node r twin y
  let h := node s twin y
  let m := tailBox twin y
  let e := remainder twin i
  ⟨evaluate twin false l h y m e, evaluate twin true l h y m e⟩

end LogMoment.Deviation
