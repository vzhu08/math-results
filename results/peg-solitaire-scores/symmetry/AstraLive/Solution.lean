import AstraLive.Upper
import AstraLive.Layer5

theorem SmartGame.symmetric_degree :
    let holes := (List.range 49).filter fun i =>
      (2 ≤ i / 7 && i / 7 ≤ 4) || (2 ≤ i % 7 && i % 7 ≤ 4)
    let start := holes.foldl (fun (p : Nat) i => p + 2^i) 0 - 2^24
    let jumps : List (Nat × Nat × Nat) := holes.flatMap fun i =>
      [1,7].flatMap fun d =>
        if (d == 7 || i % 7 ≤ 4) && holes.contains (i + d) &&
            holes.contains (i + 2*d) then
          [(i, i+d, i+2*d), (i+2*d, i+d, i)]
        else []
    let allowed := fun p : Nat => jumps.filter fun (a,b,c) =>
      p.testBit a && p.testBit b && !p.testBit c
    let after := fun (p : Nat) (j : Nat × Nat × Nat) =>
      p - 2^j.1 - 2^j.2.1 + 2^j.2.2
    let zone := fun i : Nat =>
      let x := (i / 7 - 3) + (3 - i / 7)
      let y := (i % 7 - 3) + (3 - i % 7)
      10 * max x y + min x y
    let single : Nat → Int := fun x => match x with
      | 31 => -3 | 30 => -4 | 21 => 2 | 20 => 2 | 0 => 1 | _ => 0
    let bonus : Nat → Nat → Int := fun x y => match max x y, min x y with
      | 31, 30 => -3 | 31, 21 => 1 | 30, 20 => 2 | 21, 20 => -1
      | 21, 11 => 3 | 20, 10 => 4 | 11, 10 => -2 | 10, 0 => 3 | _, _ => 0
    let edges := holes.flatMap fun i =>
      [1,7].filterMap fun d =>
        if (d == 7 || i % 7 < 6) && holes.contains (i+d) then
          some (i, i+d)
        else none
    let score := fun p : Nat =>
      let v := holes.foldl (fun (s : Int) i =>
        if p.testBit i then s + single (zone i) else s) 0
      edges.foldl (fun (s : Int) e =>
        if p.testBit e.1 && p.testBit e.2 then
          s + bonus (zone e.1) (zone e.2) else s) v
    let best := fun p : Nat =>
      let moves := (allowed p).map (after p)
      moves.filter fun q => moves.all fun r => decide (score r ≤ score q)
    let layer := fun n : Nat => Nat.rec (motive := fun _ => List Nat)
      [start] (fun _ prev => prev.flatMap best) n
    let kind := fun j : Nat × Nat × Nat => (zone j.1, zone j.2.1, zone j.2.2)
    ((List.range 31).all fun n => (layer n).all fun p =>
      !(allowed p).isEmpty) = true ∧
    layer 31 ≠ [] ∧ ((layer 31).all fun p => p == 2^24) = true ∧
    ∀ priority : Nat × Nat × Nat → ℝ, ∃ path : List Nat,
      path.head? = some start ∧ path.length ≤ 32 ∧
      (∀ pq ∈ path.zip path.tail, ∃ j ∈ allowed pq.1,
        after pq.1 j = pq.2 ∧
        ∀ k ∈ allowed pq.1, priority (kind k) ≤ priority (kind j)) ∧
      ∃ t : Nat, path.getLast? = some t ∧ allowed t = [] ∧
        2 ≤ (holes.filter t.testBit).length := by
  exact ⟨SmartGame.Cert.upper.1, SmartGame.Cert.upper.2.1,
    SmartGame.Cert.upper.2.2, SmartGame.Cert.obstruction⟩
