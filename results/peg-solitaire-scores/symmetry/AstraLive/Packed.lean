import AstraLive.Table

namespace SmartGame.Cert

/-- Twelve rows, each spanning the four lanes of legal jump slots. -/
def unitRows := (2^(256*12)-1) / (2^256-1)

def block (A k : Nat) := (A >>> (256*k)) &&& (2^256-1)

/-- Broadcast a set of slots to all rows already containing slot a. -/
def spread (R a cover : Nat) :=
  R ||| (((R >>> a) &&& unitRows) * (cover &&& (2^256-1)))

private theorem block_units (k : Nat) (hk : k < 12) :
    block unitRows k = 1 ∧
    unitRows % (2^(256*k)) * (2^256-1) < 2^(256*k) := by
  have hb : ∀ i ∈ List.range 12, block unitRows i = 1 ∧
      unitRows % (2^(256*i)) * (2^256-1) < 2^(256*i) := by decide +kernel
  exact hb k (List.mem_range.mpr hk)

private theorem mul_block (x y k : Nat) (hk : k < 12) (hy : y ≤ 2^256-1) :
    block ((x &&& unitRows) * y) k =
      if x.testBit (256*k) then y else 0 := by
  have he := block_units k hk
  let p := x &&& unitRows
  let n := 2^(256*k)
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hr : p % n ≤ unitRows % n := by
    unfold p n
    rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    exact Nat.and_le_right
  have hlt : p % n * y < n := lt_of_le_of_lt (Nat.mul_le_mul hr hy) he.2
  have hdiv : p*y / n = p/n * y := by
    calc
      _ = (p % n * y + n * (p / n * y)) / n := by
        rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.add_comm (_ % _), Nat.div_add_mod]
      _ = _ := by rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hp : p/n % 2^256 = if x.testBit (256*k) then 1 else 0 := by
    change (p / 2^(256*k)) % 2^256 = _
    rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]
    unfold p
    rw [Nat.shiftRight_and_distrib, Nat.and_assoc, show (unitRows >>> (256*k)) &&& (2^256-1) = 1 from he.1,
      Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    have h := Nat.mod_lt (x / 2^(256*k)) (by decide : 0 < 2)
    simp only [decide_eq_true_eq]
    split <;> omega
  unfold block
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  change p*y/n % 2^256 = _
  have hy' : y < 2^256 := by omega
  rw [hdiv, Nat.mul_mod, hp, Nat.mod_eq_of_lt hy']
  split
  · rw [one_mul, Nat.mod_eq_of_lt hy']
  · simp

lemma bit_block (R k i : Nat) (hi : i < 256) :
    (block R k).testBit i = R.testBit (256*k+i) := by
  rw [block, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  simp [hi]

lemma spread_row (R a cover k : Nat) (ha : a < 256) (hk : k < 12) :
    block (spread R a cover) k = block R k |||
      (if (block R k).testBit a then cover &&& (2^256-1) else 0) := by
  have hor (u v : Nat) : block (u ||| v) k = block u k ||| block v k := by
    rw [block, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    rfl
  rw [spread, hor, mul_block _ _ _ hk Nat.and_le_right, Nat.testBit_shiftRight,
    bit_block R k a ha, Nat.add_comm a]

end SmartGame.Cert
