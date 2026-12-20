import AstraLive.Demand

/-! Small prime powers. A table is allowed to end anywhere. The proof alongside it
guarantees there are no missing possible odd components before an entry. -/

namespace Unitary

theorem Component.not_split {x d : ℕ} (h : Component x) (hd : d ∣ x)
    (hlo : 1 < d) (hhi : d < x) (cop : Nat.Coprime d (x/d)) : False := by
  obtain ⟨p, e, hp, _, he⟩ := h
  by_cases hz : p ∣ d
  · have hn : ¬p ∣ x/d := hp.coprime_iff_not_dvd.mp (cop.coprime_dvd_left hz)
    have h' := (hp.coprime_iff_not_dvd.mpr hn).pow_left e
    rw [← he] at h'
    have hh := (Nat.coprime_self (x/d)).mp (h'.coprime_dvd_left (Nat.div_dvd_of_dvd hd))
    have := Nat.mul_div_cancel' hd
    rw [hh, mul_one] at this
    omega
  · have h' := (hp.coprime_iff_not_dvd.mpr hz).pow_left e
    rw [← he] at h'
    exact hlo.ne ((Nat.coprime_self d).mp (h'.coprime_dvd_left hd)).symm

def Complete : ℕ → List ℕ → Prop
  | _, [] => True
  | l, c :: cs => (∀ x, Component x → x % 2 = 1 → l ≤ x → c ≤ x) ∧
    Component c ∧ Complete (c+1) cs

theorem Complete.mono {l l' : ℕ} {cs : List ℕ} (h : Complete l cs) (hw : l ≤ l') :
    Complete l' cs := by
  cases cs with
  | nil => trivial
  | cons c cs =>
    rw [Complete] at h ⊢
    exact ⟨fun x hx ho hl => h.1 x hx ho (hw.trans hl), h.2⟩

structure Table where
  start : ℕ
  values : List ℕ
  valid : Complete start values

def Table.stop (l : ℕ) : Table := ⟨l, [], by trivial⟩

def Table.insert (c : ℕ) (p : Prime) (e : ℕ) (s : Table)
    (h : ((p.val ^ e).beq c && (1:ℕ).ble e && s.start.ble (c+1)) = true) : Table :=
  ⟨c, c :: s.values, by
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    rw [Complete]
    exact ⟨fun _ _ _ hx => hx, ⟨p.val, e, p.isPrime, h.1.2, h.1.1.symm⟩,
      s.valid.mono h.2⟩⟩

def Table.skip (l d : ℕ) (s : Table)
    (h : (s.start.ble (l+1) && ((l % 2).beq 0 ||
      ((2:ℕ).ble d && (d+1).ble l && (l % d).beq 0 && (Nat.gcd d (l/d)).beq 1))) = true) :
    Table := ⟨l, s.values, by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  have hs := s.valid
  cases he : s.values with
  | nil => trivial
  | cons c cs =>
    rw [he, Complete] at hs
    rw [Complete]
    refine ⟨fun x hx ho hl => hs.1 x hx ho ?_, hs.2⟩
    have : l ≠ x := by
      rintro rfl
      rcases h.2 with hz | hh
      · omega
      · exact hx.not_split (Nat.dvd_of_mod_eq_zero hh.1.2) hh.1.1.1 hh.1.1.2 hh.2
    omega⟩

end Unitary
