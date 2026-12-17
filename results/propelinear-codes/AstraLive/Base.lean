import AstraLive.Rule

noncomputable section
open Propelinear
namespace BinaryCube

-- Input-coordinate permutations for the Table 4 group, indexed by its vector.
private def left (x : Vec (Fin 4)) : Fin 4 → Fin 4 :=
  match x 0, x 1, x 2, x 3 with
  | false, false, false, false => ![0,1,2,3]
  | true, false, false, false => ![3,0,1,2]
  | false, true, false, false => ![2,1,0,3]
  | true, true, false, false => ![2,3,0,1]
  | false, false, true, false => ![0,3,2,1]
  | true, false, true, false => ![3,2,1,0]
  | false, true, true, false => ![1,0,3,2]
  | true, true, true, false => ![1,2,3,0]
  | false, false, false, true => ![1,2,3,0]
  | true, false, false, true => ![1,0,3,2]
  | false, true, false, true => ![3,2,1,0]
  | true, true, false, true => ![0,3,2,1]
  | false, false, true, true => ![2,3,0,1]
  | true, false, true, true => ![2,1,0,3]
  | false, true, true, true => ![3,0,1,2]
  | true, true, true, true => ![0,1,2,3]

private def right (x : Vec (Fin 4)) : Fin 4 → Fin 4 :=
  if x 3 then ![1,0,2,3] else ![0,1,2,3]

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

private def L : Rule (Fin 4) where
  p := left
  inj := by decide +kernel
  compose := by decide +kernel

private def R : Rule (Fin 4) where
  p := right
  inj := by decide +kernel
  compose := by decide +kernel

def base : Link (Fin 4) where
  L := L
  R := R
  sep := by decide +kernel
  a := 2
  fixed := by decide +kernel
  unused := by
    intro x y h j
    change right x j = right y j
    unfold right
    rw [h 3 (by decide)]

end BinaryCube
