import AstraLive.Cards

open Finset
noncomputable section
namespace GraphPolynomial
namespace Collision
open Peel

variable {n : ℕ} {A B : Mat n} {x y z a b c d : Fin n} {e : Pair n}

lemma tri_good (ha : Simple A) (ht : triangle A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Good A (fork a b c).charpoly := by
  obtain ⟨f,hf,h⟩ := ht
  let x := f 0
  let y := f 1
  let z := f 2
  have hxy : x ≠ y := hf.ne (by decide)
  have hxz : x ≠ z := hf.ne (by decide)
  have hyz : y ≠ z := hf.ne (by decide)
  change edges A = {pair x y,pair y z,pair z x} at h
  have hn₁ : pair x y ≠ pair y z := by rw [Ne,pair_eq]; grind
  have hn₂ : pair y z ≠ pair z x := by rw [Ne,pair_eq]; grind
  have hn₃ : pair z x ≠ pair x y := by rw [Ne,pair_eq]; grind
  constructor
  · rw [h,card_insert_of_notMem (by simp [hn₁,Ne.symm hn₃]),card_pair hn₂]
  intro e he
  rw [h,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · apply good_card ha _ hn₃ _ _ hxz.symm hyz.symm hxy hab hac hbc
    · rw [h,symm_pair z y,pair_comm (pair y z)]
    · rw [symm_pair z y]; exact hn₁.symm
    · simp [ends_pair]
  · apply good_card ha _ hn₁ _ _ hxy hxz hyz hab hac hbc
    · rw [h,symm_pair x z,insert_comm (pair x y)]
    · rw [symm_pair x z]; exact hn₂.symm
    · simp [ends_pair]
  · apply good_card ha _ hn₂ _ _ hyz hxy.symm hxz.symm hab hac hbc
    · rw [h,symm_pair y x]
      ext i
      simp only [mem_insert,mem_singleton]
      tauto
    · rw [symm_pair y x]; exact hn₃.symm
    · simp [ends_pair]

lemma claw_good (ha : Simple A) (ht : claw A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Good A (fork a b c).charpoly := by
  obtain ⟨f,hf,h⟩ := ht
  let x := f 0
  let y := f 1
  let z := f 2
  let w := f 3
  have hxy : x ≠ y := hf.ne (by decide)
  have hxz : x ≠ z := hf.ne (by decide)
  have hxw : x ≠ w := hf.ne (by decide)
  have hyz : y ≠ z := hf.ne (by decide)
  have hyw : y ≠ w := hf.ne (by decide)
  have hzw : z ≠ w := hf.ne (by decide)
  change edges A = {pair x y,pair x z,pair x w} at h
  have hn₁ : pair x y ≠ pair x z := by rw [Ne,pair_eq]; grind
  have hn₂ : pair x z ≠ pair x w := by rw [Ne,pair_eq]; grind
  have hn₃ : pair x w ≠ pair x y := by rw [Ne,pair_eq]; grind
  constructor
  · rw [h,card_insert_of_notMem (by simp [hn₁,Ne.symm hn₃]),card_pair hn₂]
  intro e he
  rw [h,mem_insert,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl|rfl
  · exact good_card ha h hn₁.symm hn₃ (by simp [ends_pair]) hxz hxw hzw hab hac hbc
  · apply good_card ha _ hn₁ hn₂.symm (by simp [ends_pair]) hxy hxw hyw hab hac hbc
    rw [h,insert_comm (pair x y)]
  · apply good_card ha _ hn₃.symm hn₂ (by simp [ends_pair]) hxy hxz hyz hab hac hbc
    rw [h]
    ext i
    simp only [mem_insert,mem_singleton]
    tauto

lemma constant_deck {f : Mat n → Pair n → Mat n} {p : Polynomial ℤ}
    (hc : (edges A).card = 3) (h : ∀ e ∈ edges A, (f A e).charpoly = p) :
    deck A f = Multiset.replicate 3 p := by
  have h' : deck A f = (edges A).val.map (fun _ => p) := Multiset.map_congr rfl h
  rw [h', Multiset.map_const', Finset.card_val, hc]

lemma match_decks {p : Polynomial ℤ} (ha : Good A p) (hb : Good B p) : agree A B := by
  constructor
  · rw [constant_deck ha.1 (fun e he => (ha.2 e he).1),
      constant_deck hb.1 (fun e he => (hb.2 e he).1)]
  · have hp (D : Mat n) (hd : Good D p) :
        deck D pin = Multiset.replicate 3 (0 : Mat n).charpoly :=
      constant_deck hd.1 (fun e he => by rw [(hd.2 e he).2])
    rw [hp A ha, hp B hb]

end Collision
end GraphPolynomial
