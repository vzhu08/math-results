import Mathlib.Data.Nat.Basic

theorem SmartGame.greedy_center :
    let holes := (List.range 49).filter fun i =>
      (2 ≤ i / 7 && i / 7 ≤ 4) || (2 ≤ i % 7 && i % 7 ≤ 4)
    let start := holes.foldl (fun (p : Nat) i => p + 2^i) 0 - 2^24
    let jumps : List (Nat × Nat × Nat) := holes.flatMap fun i =>
      [1,7].flatMap fun d =>
        if (d == 7 || i % 7 ≤ 4) && holes.contains (i + d) &&
            holes.contains (i + 2*d) then
          [(i, i+d, i+2*d), (i+2*d, i+d, i)]
        else []
    let moves := fun p : Nat => jumps.filterMap fun (a,b,c) =>
      if p.testBit a && p.testBit b && !p.testBit c then
        some (p - 2^a - 2^b + 2^c)
      else none
    let weights : List Int := [
       0, 0,-2, 0,-1, 0, 0,
       0, 0,-1, 2, 1, 0, 0,
       0,-2,-1, 2,-2, 1, 0,
      -1,-1, 2, 3, 1, 1,-1,
      -1,-1,-2, 0, 0,-1,-1,
       0, 0, 0,-2, 2, 0, 0,
       0, 0,-3, 0,-2, 0, 0]
    let score := fun p : Nat => holes.foldl (fun (v : Int) i =>
      if p.testBit i then v + (weights[i]?).getD 0 else v) 0
    ∃ play : List Nat, play.length = 32 ∧ play.head? = some start ∧
      play.getLast? = some (2^24) ∧ (moves (2^24)).isEmpty = true ∧
      ((play.zip play.tail).all fun (p,q) =>
        (moves p).contains q && (moves p).all fun r =>
          r == q || decide (score r < score q)) = true := by
  refine ⟨[124141717933596, 123864709320220, 123865246191132, 123865778834972,
    106137227578908, 106273584401948, 106273592724508, 106273861159964,
    106271176805404, 106260439387164, 106264700537884, 106264532765724,
    106264799087644, 106265067523100, 106262383168540, 18301452946460,
    572901690396, 573438561308, 575586044956, 554111208476,
    554111468556, 554077654028, 554077654032, 60427280,
    60687360, 26872832, 25562112, 58852352,
    75629568, 92274688, 100663296, 16777216], ?_⟩
  decide +kernel
