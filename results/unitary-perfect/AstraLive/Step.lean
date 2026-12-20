import AstraLive.Residual

/-! Exact rational updates and necessary tests for *any* one remaining component. -/

namespace Unitary

def numer (u b c : ℕ) := (u*c) / Nat.gcd (u*c) (b*(c+1))
def denom (u b c : ℕ) := (b*(c+1)) / Nat.gcd (u*c) (b*(c+1))

variable {m u b l t c : ℕ} {xs : List ℕ}

theorem Rest.take (h : Rest m u b l (c::xs)) (ht : ∀ x ∈ xs, t ≤ x) :
    Rest (m*c) (numer u b c) (denom u b c) t xs := by
  have hc : 0 < c := Nat.lt_trans Nat.zero_lt_one (h.comp c (by simp)).one_lt
  have hn := Nat.mul_pos h.upos hc
  have hd := Nat.mul_pos h.bpos (Nat.succ_pos c)
  have hg := Nat.gcd_pos_of_pos_left (b*(c+1)) hn
  obtain ⟨ha, hb⟩ := Nat.gcd_dvd (u*c) (b*(c+1))
  have he := h.balance
  rw [List.prod_cons, succs_cons, ← mul_assoc, ← mul_assoc] at he
  have hcop := h.cop
  rw [List.prod_cons, Nat.coprime_mul_iff_right] at hcop
  obtain ⟨hcxs, hp⟩ := List.pairwise_cons.mp h.pairs
  refine ⟨Nat.mul_pos h.mpos hc, Nat.div_pos (Nat.le_of_dvd hn ha) hg,
    Nat.div_pos (Nat.le_of_dvd hd hb) hg, (Nat.coprime_div_gcd_div_gcd hg).symm,
    ?_, ?_, hcop.2.mul_left (cop_prod hcxs), hp, ?_, ?_, ht⟩
  · simpa only [List.prod_cons, mul_assoc] using h.size
  · apply Nat.eq_of_mul_eq_mul_left hg
    unfold numer denom
    rw [← mul_assoc, Nat.mul_div_cancel' ha, ← mul_assoc, Nat.mul_div_cancel' hb, he]
  · exact fun x hx => h.comp x (List.mem_cons_of_mem _ hx)
  · exact fun x hx => h.odd x (List.mem_cons_of_mem _ hx)

theorem Rest.other (h : Rest m u b l (c::xs)) (x : ℕ) (hx : x ∈ xs) : x ≠ c := by
  rintro rfl
  have := (Nat.coprime_self x).mp ((List.pairwise_cons.mp h.pairs).1 x hx)
  have := (h.comp x (by simp)).one_lt
  omega

/-- The components in the unknown list have disjoint bases. -/
theorem Rest.apart (h : Rest m u b l xs) (hx : c ∈ xs) : Nat.Coprime m c := by
  have h' := (h.perm (List.perm_cons_erase hx)).cop
  rw [List.prod_cons, Nat.coprime_mul_iff_right] at h'
  exact h'.1

/-- A cheap test independent of the order of assignment. -/
def allowed (m u b c : ℕ) : Bool :=
  (Nat.gcd m c).beq 1 && (Nat.gcd (m*c) (denom u b c)).beq 1

theorem Rest.allowed (h : Rest m u b l xs) (hx : c ∈ xs) : Unitary.allowed m u b c = true := by
  have h' := (h.perm (List.perm_cons_erase hx)).take (t := 0) (fun _ _ => Nat.zero_le _)
  simp only [Unitary.allowed, Bool.and_eq_true, Nat.beq_eq]
  exact ⟨(h.apart hx).gcd_eq_one, h'.disjoint.gcd_eq_one⟩

/-- A locally checked branch with its correctness proof. -/
structure Rule where
  run : ℕ → ℕ → ℕ → ℕ → Bool
  sound : ∀ {m u b l}, run m u b l = true → Closed m u b l

/-- A checked subtree can be used at an explicit boundary. -/
def cut (m u b l : ℕ) (h : Closed m u b l) : Rule where
  run m' u' b' l' := m.beq m' && u.beq u' && b.beq b' && l.beq l'
  sound := by
    intro m' u' b' l' he
    simp only [Bool.and_eq_true, Nat.beq_eq] at he
    rcases he with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    exact h

def done : Rule where
  run m u b _ :=
    !(b.ble u) || !(u % 2).beq 0 && !(u.beq b) ||
    (u.beq b && (m.beq 6 || m.beq 60 || m.beq 90 || m.beq 87360 ||
      m.beq 146361946186458562560000))
  sound := by
    intro m u b l hit xs h
    cases xs with
    | nil =>
      have hu : u = b := by simpa using h.balance
      have hl : b.ble b = true := Nat.ble_eq.mpr le_rfl
      simpa [hu, Known, Nat.beq_eq, hl, or_assoc] using hit
    | cons c xs =>
      obtain ⟨hu, he⟩ := h.nonempty
      have hl : b.ble u = true := Nat.ble_eq.mpr hu.le
      simp [hl, Nat.beq_eq, hu.ne', he] at hit

def floorAt (u b l : ℕ) : ℕ := max l ((u-1)/(u-b))

theorem Rest.adjust (h : Rest m u b l (c::xs)) : Rest m u b (floorAt u b l) (c::xs) :=
  h.sharpen h.nonempty.1

end Unitary
