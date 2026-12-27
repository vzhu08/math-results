import AstraLive.Common

namespace SmartGame.Cert

/-- The four 64-bit lanes are indexed by the lower endpoint, in directions
+1, -1, +7, -7 respectively. -/
def slot (j : Nat × Nat × Nat) : Nat :=
  let (a, b, c) := j
  if b = a + 1 then a
  else if a = b + 1 then c + 64
  else if b = a + 7 then a + 128
  else c + 192

-- Masks mark the lower endpoints of the 19 triples on each axis.
private def horiz : Nat := 17738012017156
private def vert : Nat := 7576997404

/-- The center must be occupied and the endpoints must disagree.
Intersecting with the occupied endpoint then selects the direction. -/
def active (p : Nat) : Nat :=
  let h := p >>> 2
  let v := p >>> 14
  let x := (p ^^^ h) &&& (p >>> 1) &&& horiz
  let y := (p ^^^ v) &&& (p >>> 7) &&& vert
  (x &&& p) ||| ((x &&& h) <<< 64) ||| ((y &&& p) <<< 128) ||| ((y &&& v) <<< 192)

private def legalSlot (i : Nat) : Bool :=
  if i < 64 then horiz.testBit i
  else if i < 128 then horiz.testBit (i - 64)
  else if i < 192 then vert.testBit (i - 128)
  else vert.testBit (i - 192)

private def unpack (i : Nat) : Nat × Nat × Nat :=
  if i < 64 then (i, 1+i, 2+i)
  else if i < 128 then
    let k := i - 64
    (2+k, 1+k, k)
  else if i < 192 then
    let k := i - 128
    (k, 7+k, 14+k)
  else
    let k := i - 192
    (14+k, 7+k, k)

private def fits (p : Nat) (j : Nat × Nat × Nat) : Bool :=
  p.testBit j.1 && p.testBit j.2.1 && !p.testBit j.2.2

private theorem allowed_iff_fits (p : Nat) (j : Nat × Nat × Nat) :
    j ∈ allowed p ↔ j ∈ jumps ∧ fits p j = true := by
  obtain ⟨a,b,c⟩ := j
  exact List.mem_filter

-- Verify both directions of the static encoding against the original jump list.
private theorem slot_roundtrip :
    ∀ j ∈ jumps, slot j < 256 ∧ legalSlot (slot j) = true ∧ unpack (slot j) = j := by
  decide +kernel

private theorem legal_unpack :
    ((List.range 256).all fun i => !legalSlot i || jumps.contains (unpack i)) = true := by
  decide +kernel

private theorem horiz_high (i : Nat) (hi : 64 ≤ i) : horiz.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show horiz < 2 ^ 64 by decide)
    (Nat.pow_le_pow_right (by decide) hi))

private theorem vert_high (i : Nat) (hi : 64 ≤ i) : vert.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show vert < 2 ^ 64 by decide)
    (Nat.pow_le_pow_right (by decide) hi))

private theorem unpack_mem (i : Nat) (hi : legalSlot i = true) : unpack i ∈ jumps := by
  by_cases h : i < 256
  · have hh := List.all_eq_true.mp legal_unpack i (List.mem_range.mpr h)
    simpa [hi] using hh
  · simp [legalSlot, show ¬i < 64 by omega, show ¬i < 128 by omega,
      show ¬i < 192 by omega, vert_high (i-192) (by omega)] at hi

private theorem forward_bits (p m d i : Nat) :
    (((p ^^^ (p >>> (2*d))) &&& (p >>> d) &&& m) &&& p).testBit i =
      (m.testBit i && fits p (i, d+i, 2*d+i)) := by
  have aux : ∀ a b c k : Bool, (((a ^^ c) && b && k) && a) = (k && (a && b && !c)) := by decide
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, fits]
  exact aux _ _ _ _

private theorem reverse_bits (p m d i : Nat) :
    (((p ^^^ (p >>> (2*d))) &&& (p >>> d) &&& m) &&& (p >>> (2*d))).testBit i =
      (m.testBit i && fits p (2*d+i, d+i, i)) := by
  have aux : ∀ a b c k : Bool, (((a ^^ c) && b && k) && c) = (k && (c && b && !a)) := by decide
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, fits]
  exact aux _ _ _ _

private theorem active_bit (p i : Nat) :
    (active p).testBit i = (legalSlot i && fits p (unpack i)) := by
  simp only [active, Nat.testBit_or, Nat.testBit_shiftLeft]
  rw [forward_bits p horiz 1, reverse_bits p horiz 1, forward_bits p vert 7,
    reverse_bits p vert 7]
  by_cases h : i < 64
  · simp [legalSlot, unpack, h, show ¬i ≥ 64 by omega, show ¬i ≥ 128 by omega,
      show ¬i ≥ 192 by omega]
  by_cases k : i < 128
  · simp [legalSlot, unpack, h, k, horiz_high i (by omega), show i ≥ 64 by omega,
      show ¬i ≥ 128 by omega, show ¬i ≥ 192 by omega]
  by_cases l : i < 192
  · simp [legalSlot, unpack, h, k, l, horiz_high i (by omega), horiz_high (i-64) (by omega),
      show i ≥ 128 by omega, show ¬i ≥ 192 by omega]
  · simp [legalSlot, unpack, h, k, l, horiz_high i (by omega), horiz_high (i-64) (by omega),
      vert_high (i-128) (by omega), show i ≥ 192 by omega]

theorem active_iff (p : Nat) (j : Nat × Nat × Nat) (hj : j ∈ jumps) :
    (active p).testBit (slot j) = true ↔ j ∈ allowed p := by
  obtain ⟨_, hv, hu⟩ := slot_roundtrip j hj
  rw [active_bit, hv, hu, Bool.true_and, allowed_iff_fits, and_iff_right hj]

theorem active_zero (p : Nat) : active p = 0 ↔ allowed p = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro hp j hj
    have h := (active_iff p j ((allowed_iff_fits p j).mp hj).1).mpr hj
    simp [hp] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [active_bit, Nat.zero_testBit, Bool.eq_false_iff]
    intro hi
    rw [Bool.and_eq_true] at hi
    exact h (unpack i) ((allowed_iff_fits p _).mpr ⟨unpack_mem i hi.1, hi.2⟩)

end SmartGame.Cert
