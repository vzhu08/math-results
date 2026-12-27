import Mathlib.Basic.Real.Basic

noncomputable section
namespace SmartGame.Cert

def holes := (List.range 49).filter fun i =>
  (2 ≤ i / 7 && i / 7 ≤ 4) || (2 ≤ i % 7 && i % 7 ≤ 4)

def start := holes.foldl (fun (p : Nat) i => p + 2^i) 0 - 2^24

def jumps : List (Nat × Nat × Nat) := holes.flatMap fun i =>
  [1,7].flatMap fun d =>
    if (d == 7 || i % 7 ≤ 4) && holes.contains (i + d) &&
        holes.contains (i + 2*d) then
      [(i, i+d, i+2*d), (i+2*d, i+d, i)]
    else []

def allowed := fun p : Nat => jumps.filter fun (a,b,c) =>
  p.testBit a && p.testBit b && !p.testBit c

def after := fun (p : Nat) (j : Nat × Nat × Nat) =>
  p - 2^j.1 - 2^j.2.1 + 2^j.2.2

def zone := fun i : Nat =>
  let x := (i / 7 - 3) + (3 - i / 7)
  let y := (i % 7 - 3) + (3 - i % 7)
  10 * max x y + min x y

def single : Nat → Int := fun x => match x with
  | 31 => -3 | 30 => -4 | 21 => 2 | 20 => 2 | 0 => 1 | _ => 0

def bonus : Nat → Nat → Int := fun x y => match max x y, min x y with
  | 31, 30 => -3 | 31, 21 => 1 | 30, 20 => 2 | 21, 20 => -1
  | 21, 11 => 3 | 20, 10 => 4 | 11, 10 => -2 | 10, 0 => 3 | _, _ => 0

def edges := holes.flatMap fun i =>
  [1,7].filterMap fun d =>
    if (d == 7 || i % 7 < 6) && holes.contains (i+d) then
      some (i, i+d)
    else none

def score := fun p : Nat =>
  let v := holes.foldl (fun (s : Int) i =>
    if p.testBit i then s + single (zone i) else s) 0
  edges.foldl (fun (s : Int) e =>
    if p.testBit e.1 && p.testBit e.2 then
      s + bonus (zone e.1) (zone e.2) else s) v

def best := fun p : Nat =>
  let moves := (allowed p).map (after p)
  moves.filter fun q => moves.all fun r => decide (score r ≤ score q)

def layer := fun n : Nat => Nat.rec (motive := fun _ => List Nat)
  [start] (fun _ prev => prev.flatMap best) n

def kind := fun j : Nat × Nat × Nat => (zone j.1, zone j.2.1, zone j.2.2)

end SmartGame.Cert
