import AstraLive.CycleMinors

open Finset
noncomputable section
namespace GraphPolynomial
namespace CycleAux

variable {n : ℕ} {A : Mat n} {S : Finset (Fin n)} {x y z : Fin n}

def pathVal (m : ℕ) : ℤ := if m % 2 = 0 then (-1)^(m/2) else 0

lemma path_succ (m : ℕ) : pathVal (m+2) = -pathVal m := by
  unfold pathVal
  rw [show (m+2)%2 = m%2 by omega, show (m+2)/2 = m/2+1 by omega, pow_succ]
  split <;> ring

lemma erase_pair (S : Finset (Fin n)) (x y : Fin n) :
    S \ {x,y} = (S.erase x).erase y := by
  ext i
  simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase]
  tauto

lemma path_value (ha : Simple A) (p : Chain A S x y) : val A S = pathVal S.card := by
  induction S using Finset.strongInductionOn generalizing x y with
  | _ S ih =>
    by_cases h : x = y
    · subst y
      have he := p.singleton ha
      have hz : Isolate A S := by
        refine ⟨x,p.left,?_⟩
        rw [he]
        ext i
        by_cases hi : i = x <;> simp [hi, mem_nbr, ha.1]
      rw [val_isolate ha hz, he, card_singleton]
      norm_num [pathVal]
    obtain ⟨z,hz,p'⟩ := p.step ha h
    have h' : val A ((S.erase x).erase z) = pathVal ((S.erase x).erase z).card := by
      by_cases hzy : z = y
      · subst z
        rw [p'.singleton ha, erase_singleton, val_empty, card_empty]
        norm_num [pathVal]
      obtain ⟨w,_,p''⟩ := p'.step ha hzy
      have hss : (S.erase x).erase z ⊂ S :=
        ⟨(erase_subset _ _).trans (erase_subset _ _),
          fun h => notMem_erase x S (erase_subset z _ (h p.left))⟩
      exact ih _ hss p''
    have hpos := card_pos.mpr (show (S.erase x).Nonempty from ⟨z,p'.left⟩)
    have he1 := card_erase_of_mem p.left
    have hc : ((S.erase x).erase z).card + 2 = S.card := by
      rw [card_erase_of_mem p'.left]
      omega
    rw [val_leaf ha p.left hz, erase_pair, h', ← path_succ, hc]

lemma endpoint_value (ha : Simple A) (p : Chain A S x y) (hne : x ≠ y) :
    val A (S.erase x) = pathVal (S.card - 1) := by
  obtain ⟨z,_,p'⟩ := p.step ha hne
  rw [path_value ha p', card_erase_of_mem p.left]

lemma cycle_formula (ha : Simple A) (hk : 3 ≤ S.card)
    (hd : ∀ i ∈ S, (nbr A S i).card = 2)
    (hc : ∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ i ∈ U, (nbr A U i).card < 2) :
    val A S = 2 * pathVal S.card - 2 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,z,hyz,hr⟩ := card_eq_two.mp (hd x hx)
  have p := cut_vertex ha hd hc hx hyz hr
  rw [cycle_expand ha hx hyz hr p, endpoint_value ha p hyz, endpoint_value ha p.flip hyz.symm,
    card_erase_of_mem hx]
  have h : pathVal S.card = -pathVal (S.card - 1 - 1) := by
    exact (congrArg pathVal (show S.card = S.card - 1 - 1 + 2 by omega)).trans (path_succ _)
  rw [h]
  ring

end CycleAux
open CycleAux

theorem cycle_values {n : ℕ} {A : Mat n} {S : Finset (Fin n)} (ha : Simple A)
    (hk : 3 ≤ S.card) (hd : ∀ x ∈ S, (nbr A S x).card = 2)
    (hc : ∀ U : Finset (Fin n), U ⊂ S → U.Nonempty → ∃ x ∈ U, (nbr A U x).card < 2) :
    (Even S.card → val A S = 2 * (-1:ℤ)^(S.card/2) - 2 ∧
      ∀ e ∈ within A S, Odd (val A (S \ ends e))) ∧
    (Odd S.card → val A S = -2 ∧ ∀ e ∈ within A S, val (del A e) S = 0) := by
  have hv := cycle_formula ha hk hd hc
  constructor
  · intro heven
    have hm := Nat.even_iff.mp heven
    refine ⟨by simpa [pathVal, hm] using hv, ?_⟩
    intro e he
    obtain ⟨_, hx, hy, heq⟩ := within_info he
    obtain ⟨z,hz,_,p⟩ := cut_at_edge ha hd hc hx (mem_nbr.mpr ⟨hy,heq⟩)
    rw [ends, erase_pair, endpoint_value ha p hz, card_erase_of_mem hx, pathVal,
      ite_eq_left (by omega)]
    exact odd_neg_one.pow
  intro hodd
  have hm := Nat.odd_iff.mp hodd
  refine ⟨by simpa [pathVal, hm] using hv, ?_⟩
  intro e he
  rw [path_value (del_simple ha e) (cut_edge ha hd hc he)]
  simp [pathVal, hm]

end GraphPolynomial
