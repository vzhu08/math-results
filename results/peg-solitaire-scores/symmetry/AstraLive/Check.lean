import AstraLive.Packed

namespace SmartGame.Cert

/-- One subproblem records the remaining depth, board and priority rows. -/
abbrev Task := Nat × Nat × Nat

def view (R i : Nat) := block R (label i)

def unionRows (R : Nat) (xs : List Nat) : Nat :=
  xs.foldr (fun i u => view R i ||| u) 0

def extend (R chosen cover : Nat) : Nat := spread R (addr chosen) cover

/-- Each node stores a four-bit arity followed by seven bits for each
jump index. The children are read in the same order. -/
def indices (word : Nat) : List Nat :=
  (List.range (word &&& 15)).map fun i => (word >>> (4 + i*7)) &&& 127

def valid (legal : Nat) (xs : List Nat) (cover : Nat) : Bool :=
  (legal &&& cover == legal) && xs.all fun i => legal.testBit (addr i)

def terminal (bits : Nat → Nat) (p word : Nat) : Nat :=
  if (word &&& 15 == 0) && (bits p == 0) && decide (2 ≤ (holes.filter p.testBit).length)
    then word >>> 4 else 0

def node (bits : Nat → Nat) (next : Nat → Nat → Nat → Nat)
    (p : Nat) (R : Nat) (word : Nat) : Nat :=
  if word &&& 15 = 0 then terminal bits p word else
    let xs := indices word
    let cover := unionRows R xs
    if valid (bits p) xs cover then
      xs.foldl (fun w i => if w = 0 then 0 else
        next (after p (pick i)) (extend R i cover) w) (word >>> (4 + (word &&& 15)*7))
    else 0

/-- Arity 15 cites a checked subproblem, including its complete context. -/
def run (bits : Nat → Nat) (db : List Task) (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat)
    (fun p _ => terminal bits p) (fun n next p R w =>
      if w &&& 15 = 15 then
        if (n+1,p,R) ∈ db then w >>> 4 else 0
      else node bits next p R w) fuel

end SmartGame.Cert
