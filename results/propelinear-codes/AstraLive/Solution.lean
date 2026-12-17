import AstraLive.Orbit

namespace Propelinear

variable {G X : Type*} [Group G] [MulAction G X]

/-- Two subgroups with disjoint permutation images can meet only
inside the kernel of the permutation projection. -/
theorem cross_bound [Finite G] {P : Type*} [Group P] (π : G →* P)
    (o : X) (C D : Subgroup G) (hc : freeAt o C) (hd : freeAt o D)
    (hsep : C.map π ⊓ D.map π = ⊥) :
    (support o C ∩ support o D).ncard ≤
      Nat.card ↥(C ⊓ π.ker) * (differences o C D).ncard := by
  have le : C ⊓ D ≤ C ⊓ π.ker := by
    intro x hx
    refine ⟨hx.1, MonoidHom.mem_ker.mpr ?_⟩
    have both : π x ∈ C.map π ⊓ D.map π :=
      ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
    rwa [hsep, Subgroup.mem_bot] at both
  rw [support_formula o C D hc hd]
  apply Nat.mul_le_mul_right
  exact Nat.card_le_card_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

/-- The common-support test suffices both for separation and for exact
addition of the sizes of the two families. -/
theorem augment [Finite G] (o : X) (size cap : ℕ) (hlt : cap < size)
    (F H : Set (Subgroup G)) (hf : Packing o size cap F) (hh : Packing o size cap H)
    (cross : ∀ C ∈ F, ∀ D ∈ H, (support o C ∩ support o D).ncard ≤
      cap * (differences o C D).ncard) :
    Packing o size cap (F ∪ H) ∧ (F ∪ H).ncard = F.ncard + H.ncard := by
  have bound (C : Subgroup G) (a : C ∈ F) (D : Subgroup G) (b : D ∈ H) :
      Nat.card ↥(C ⊓ D) ≤ cap := by
    have h := cross C a D b
    rw [support_formula o C D (hf.1 C a).1 (hh.1 D b).1] at h
    apply Nat.le_of_mul_le_mul_right h
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    exact ⟨1, one_smul G o, 1, C.one_mem, 1, D.one_mem, inv_mul_cancel 1⟩
  have sep : Disjoint F H := by
    apply Set.disjoint_left.mpr
    intro C a b
    have h := bound C a C b
    rw [inf_idem, (hf.1 C a).2] at h
    exact hlt.not_ge h
  refine ⟨⟨?_, ?_⟩, Set.ncard_union_eq sep⟩
  · intro C hc
    exact hc.elim (hf.1 C) (hh.1 C)
  · intro C hc D hd ne
    rcases hc with a | a <;> rcases hd with b | b
    · exact hf.2 C a D b ne
    · exact bound C a D b
    · rw [inf_comm]
      exact bound D b C a
    · exact hh.2 C a D b ne

/-- Passing to subgroups preserves both freeness at the origin
and the maximum distance condition. -/
theorem descend [Finite G] (o : X) (C D : Subgroup G) (n k : ℕ)
    (hk : k ≤ n) (hc : freeAt o C) (hd : freeAt o D)
    (sc : Nat.card C = 2 ^ n) (sd : Nat.card D = 2 ^ n)
    (triv : C ⊓ D = ⊥) :
    ∃ A B : Subgroup G, A ≤ C ∧ B ≤ D ∧ freeAt o A ∧ freeAt o B ∧
      Nat.card A = 2 ^ k ∧ Nat.card B = 2 ^ k ∧ A ⊓ B = ⊥ := by
  have dvd : 2 ^ k ∣ (2 : ℕ) ^ n := pow_dvd_pow 2 hk
  obtain ⟨A, ca, ac⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two C
    (show 2 ^ k ∣ Nat.card C by rw [sc]; exact dvd)
  obtain ⟨B, cb, bd⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_two D
    (show 2 ^ k ∣ Nat.card D by rw [sd]; exact dvd)
  refine ⟨A, B, ac, bd, ?_, ?_, ca, cb, ?_⟩
  · exact fun a ha b hb h => hc a (ac ha) b (ac hb) h
  · exact fun a ha b hb h => hd a (bd ha) b (bd hb) h
  · exact le_bot_iff.mp ((inf_le_inf ac bd).trans triv.le)

end Propelinear
