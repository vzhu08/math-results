import AstraLive.Table
import AstraLive.Ratio

/-! Greedy upper bounds for the remaining ratio. Charge the least eligible
value against an actual component. Prefer the one on the same prime base. -/

namespace Unitary

private theorem select_one {c : ℕ} (hc : Component c) (d : ℕ) (ds : List ℕ)
    (hp : (d::ds).Pairwise Nat.Coprime) :
    ∃ a as', (d::ds).Perm (a::as') ∧ Nat.Coprime c as'.prod := by
  obtain ⟨p, e, hq, _, rfl⟩ := hc
  by_cases h : ∃ a ∈ (d::ds), p ∣ a
  · obtain ⟨a, ha, hd⟩ := h
    have perm := List.perm_cons_erase ha
    have hpair := List.pairwise_cons.mp (perm.pairwise hp Nat.Coprime.symm)
    exact ⟨a, _, perm, ((cop_prod hpair.1).coprime_dvd_left hd).pow_left e⟩
  · exact ⟨d, ds, List.Perm.refl _, (cop_prod fun x hx =>
      hq.coprime_iff_not_dvd.mpr (fun hd => h ⟨x, by simp [hx], hd⟩)).pow_left e⟩

/-- The original numerator and denominator stay fixed for eligibility.
The accumulated optimistic product z includes the assigned part m. -/
structure Room (m u b z s l : ℕ) (xs : List ℕ) : Prop where
  size : z * xs.prod ≤ limit
  slots : 2 ^ xs.length ∣ s
  cop : Nat.Coprime z xs.prod
  pairs : xs.Pairwise Nat.Coprime
  comp : ∀ a ∈ xs, Component a
  odd : ∀ a ∈ xs, a % 2 = 1
  floor : ∀ a ∈ xs, l ≤ a
  den : ∀ a ∈ xs, Nat.Coprime (m*a) (denom u b a)

variable {m u b z s l c a x y : ℕ} {xs ds cs : List ℕ}

theorem Room.perm (h : Room m u b z s l xs) (e : xs.Perm ds) : Room m u b z s l ds := by
  refine ⟨?_, ?_, ?_, e.pairwise h.pairs Nat.Coprime.symm, ?_, ?_, ?_, ?_⟩
  · rw [← e.prod_eq]; exact h.size
  · rw [← e.length_eq]; exact h.slots
  · rw [← e.prod_eq]; exact h.cop
  · exact fun a ha => h.comp a (e.mem_iff.mpr ha)
  · exact fun a ha => h.odd a (e.mem_iff.mpr ha)
  · exact fun a ha => h.floor a (e.mem_iff.mpr ha)
  · exact fun a ha => h.den a (e.mem_iff.mpr ha)

/-- Removing an actual component costs at least c and consumes one factor of two.
Coprimality with c forces the rest of the list strictly past c. -/
theorem Room.charge (h : Room m u b z s l (a::xs)) (hmin : ∀ i ∈ a::xs, c ≤ i)
    (hc : Component c) (hcp : Nat.Coprime c xs.prod) :
    Room m u b (z*c) (s/2) (c+1) xs := by
  have hsize := h.size
  rw [List.prod_cons, ← mul_assoc] at hsize
  have hs := h.slots
  rw [List.length_cons, pow_succ'] at hs
  have hcop := h.cop
  rw [List.prod_cons, Nat.coprime_mul_iff_right] at hcop
  refine ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hmin a (by simp)))).trans hsize,
    (Nat.dvd_div_iff_mul_dvd (dvd_trans (dvd_mul_right _ _) hs)).mpr hs,
    hcop.2.mul_left hcp, (List.pairwise_cons.mp h.pairs).2, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => h.comp i (List.mem_cons_of_mem _ hi)
  · exact fun i hi => h.odd i (List.mem_cons_of_mem _ hi)
  · intro i hi
    have hle := hmin i (List.mem_cons_of_mem _ hi)
    have hn : i ≠ c := by
      rintro rfl
      rw [(List.perm_cons_erase hi).prod_eq, List.prod_cons, Nat.coprime_mul_iff_right] at hcp
      exact hc.one_lt.ne ((Nat.coprime_self i).mp hcp.1).symm
    omega
  · exact fun i hi => h.den i (List.mem_cons_of_mem _ hi)

def eligible (m u b z c : ℕ) : Bool :=
  (Nat.gcd z c).beq 1 && (Nat.gcd (m*c) (denom u b c)).beq 1

theorem Room.eligible (h : Room m u b z s l xs) (ha : a ∈ xs) :
    Unitary.eligible m u b z a = true := by
  have hcop := h.cop
  rw [(List.perm_cons_erase ha).prod_eq, List.prod_cons, Nat.coprime_mul_iff_right] at hcop
  simp only [Unitary.eligible, Bool.and_eq_true, Nat.beq_eq]
  exact ⟨hcop.1.gcd_eq_one, (h.den a ha).gcd_eq_one⟩

/-- Try k entries in the table, then bound the suffix by j copies of the
current lower bound. The terminal test checks j against both available budgets. -/
def scan (m u b j : ℕ) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, cs, z, s, x, y, t => terminal z s x y (cs.headD t) j
  | _+1, [], _, _, _, _, _ => false
  | k+1, c::cs, z, s, x, y, _ =>
    if eligible m u b z c then
      scan m u b j k cs (z*c) (s/2) (x*c) (y*(c+1)) (c+1)
    else scan m u b j k cs z s x y (c+1)

theorem scan_sound {k j : ℕ} (ht : Complete l cs)
    (ok : scan m u b j k cs z s x y l = true) :
    y < x ∧ ∀ xs, Room m u b z s l xs → y * succs xs < x * xs.prod := by
  induction k generalizing cs z s x y l with
  | zero =>
    rw [scan] at ok
    obtain ⟨hy, hh⟩ := terminal_sound ok
    refine ⟨hy, fun xs h => hh xs ?_ h.size h.slots⟩
    cases cs with
    | nil => exact h.floor
    | cons c cs =>
      rw [Complete] at ht
      exact fun a ha => ht.1 a (h.comp a ha) (h.odd a ha) (h.floor a ha)
  | succ k ih =>
    cases cs with
    | nil => simp [scan] at ok
    | cons c cs =>
      rw [Complete] at ht
      obtain ⟨low, hc, ht⟩ := ht
      rw [scan] at ok
      split at ok
      next =>
        obtain ⟨hxy, hh⟩ := ih ht ok
        have hy : y < x := by
          by_contra! he
          exact (not_lt_of_ge (Nat.mul_le_mul he (Nat.le_succ _))) hxy
        refine ⟨hy, ?_⟩
        intro xs h
        cases xs with
        | nil => simpa using hy
        | cons d ds =>
          obtain ⟨a, as', e, hap⟩ := select_one hc d ds h.pairs
          have h' := h.perm e
          have hmin : ∀ i ∈ a::as', c ≤ i :=
            fun i hi => low i (h'.comp i hi) (h'.odd i hi) (h'.floor i hi)
          have hs := hh _ (h'.charge hmin hc hap)
          have he : succs (d::ds) = succs (a::as') := (e.map Nat.succ).prod_eq
          rw [he, e.prod_eq, succs_cons, List.prod_cons]
          exact exchange (lt_trans Nat.zero_lt_one (h'.comp a (by simp)).one_lt)
            (hmin a (by simp)) hs
      next hn =>
        obtain ⟨hxy, hh⟩ := ih ht ok
        refine ⟨hxy, fun xs h => hh _ {h with floor := ?_}⟩
        intro a ha
        have hl := low a (h.comp a ha) (h.odd a ha) (h.floor a ha)
        have : a ≠ c := by rintro rfl; exact hn (h.eligible ha)
        omega

def prune (w : Table) (k j : ℕ) : Rule where
  run m u b l := w.start.ble (floorAt u b l) &&
    scan m u b j k w.values m u u b (floorAt u b l)
  sound := by
    intro m u b l ok xs h
    obtain ⟨hw, hs⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hu, hh⟩ := scan_sound (w.valid.mono (Nat.ble_eq.mp hw)) hs
    have h' := h.sharpen hu
    have hr : Room m u b m u (floorAt u b l) xs :=
      ⟨h.size, two_budget h, h.cop, h.pairs, h.comp, h.odd, h'.floor, fun a ha =>
        ((h.perm (List.perm_cons_erase ha)).take (t := 0) (fun _ _ => Nat.zero_le _)).disjoint⟩
    exact (ne_of_lt (hh xs hr) h.balance.symm).elim

end Unitary
