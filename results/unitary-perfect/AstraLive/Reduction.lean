import AstraLive.Greedy
import AstraLive.Divisors

/-! From arbitrary integers to the 166 possible initial states. -/

namespace Unitary

def Root (a : ℕ) : Prop := Closed (2^a) (2 * 2^a) (2^a + 1) 3
def Block (i j : ℕ) : Prop := ∀ a, i ≤ a → a < j → Root a

theorem singleton {i : ℕ} (h : Root i) : Block i (i+1) := by
  intro a ha hb
  rwa [show a = i by omega]

theorem combine {i j k : ℕ} (left : Block i j) (right : Block j k) : Block i k := by
  intro a ha hb
  rcases lt_or_ge a j with h | h
  · exact left a ha h
  · exact right a h hb

theorem even_prod {xs : List ℕ} (hc : ∀ x ∈ xs, Component x)
    (hp : xs.Pairwise Nat.Coprime) (hs : xs.prod ≤ limit)
    (he : succs xs = 2 * xs.prod) : 2 ∣ xs.prod := by
  by_contra hn
  have ho : ∀ x ∈ xs, x % 2 = 1 := by
    intro x hx
    have hd : x ∣ xs.prod := by
      rw [(List.perm_cons_erase hx).prod_eq, List.prod_cons]
      exact dvd_mul_right _ _
    have hh : ¬ 2 ∣ x := fun h => hn (h.trans hd)
    omega
  have h : Rest 1 2 1 1 xs :=
    ⟨by decide, by decide, by decide, by decide, by simpa, by simpa using he.symm,
      by simp, hp, hc, ho, fun x hx => le_of_lt (hc _ hx).one_lt⟩
  have hsmall := Nat.le_of_dvd (by decide : 0 < 2) (two_budget h)
  match xs with
  | [] => simp at he
  | [x] =>
    have hh := (hc x (by simp)).one_lt
    simp at he
    omega
  | x::y::xs =>
    have hl : 2^2 ≤ (2:ℕ)^(x::y::xs).length :=
      Nat.pow_le_pow_right (by decide) (by simp)
    omega

theorem start {a : ℕ} {xs : List ℕ} (ha : 1 ≤ a)
    (hc : ∀ x ∈ 2^a::xs, Component x) (hp : (2^a::xs).Pairwise Nat.Coprime)
    (hs : (2^a::xs).prod ≤ limit) (he : succs (2^a::xs) = 2 * (2^a::xs).prod) :
    Rest (2^a) (2 * 2^a) (2^a + 1) 3 xs := by
  have hpos : 0 < (2:ℕ)^a := pow_pos (by decide) _
  have h2 : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 (by omega)
  have hodd : Nat.Coprime (2^a+1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ 2^a+1)).symm
  obtain ⟨ha', hp'⟩ := List.pairwise_cons.mp hp
  have ho : ∀ x ∈ xs, x % 2 = 1 := by
    intro x hx
    have hh := Nat.prime_two.coprime_iff_not_dvd.mp ((ha' x hx).coprime_dvd_left h2)
    omega
  have hx : ∀ x ∈ xs, Component x := fun x h => hc x (List.mem_cons_of_mem _ h)
  rw [succs_cons, List.prod_cons, ← mul_assoc] at he
  exact ⟨hpos, Nat.mul_pos (by decide) hpos, Nat.succ_pos _,
    hodd.mul_right (Nat.coprime_self_add_left.mpr (by simp)), hs, he.symm,
    cop_prod ha', hp', hx, ho, fun x h => by
      have := (hx x h).one_lt
      have := ho x h
      omega⟩

theorem reduction (roots : Block 1 167) {n : ℕ} (hn : 0 < n) (hs : n ≤ limit)
    (he : (unitary n).sum id = 2*n) : Known n := by
  obtain ⟨xs, rfl, hp, hc⟩ := decompose n hn
  rw [divisor_formula hp hc] at he
  obtain ⟨i, hi⟩ := some_power Nat.prime_two hc (even_prod hc hp hs he)
  rw [← pow_succ'] at hi
  have e := List.perm_cons_erase hi
  have ep := e.prod_eq
  have es : succs xs = succs (2^(i+1)::xs.erase (2^(i+1))) := (e.map Nat.succ).prod_eq
  rw [ep] at hs ⊢
  rw [ep, es] at he
  have h := start (a := i+1) (by omega) (fun x hx => hc x (e.mem_iff.mpr hx))
    (e.pairwise hp Nat.Coprime.symm) hs he
  have hu : i+1 < 167 := by
    by_contra! hn'
    have hl : (2:ℕ)^167 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) hn'
    have ht : limit < (2:ℕ)^167 * (2^167+1) := by decide +kernel
    exact (not_le_of_gt ht) ((Nat.mul_le_mul hl (Nat.add_le_add_right hl 1)).trans h.budget)
  exact roots _ (by omega) hu _ h

end Unitary
