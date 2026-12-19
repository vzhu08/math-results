import FormalConjectures.ErdosProblems.«273»

/-!
# Eleven shifted-prime congruences

Vincent Zhu (research direction), with OpenAI Codex for the proof and code.
For the variant allowing p = 3, Selfridge established existence via 360
(Erdős and Graham, 1980, p. 24). Here the eleven moduli divide 576.
-/

namespace Erdos273

private theorem generator_dvd_of_span_eq {a b : ℕ}
    (h : Ideal.span {a} = Ideal.span {b}) : a ∣ b := by
  apply Ideal.mem_span_singleton.mp
  rw [h]
  exact Ideal.mem_span_singleton.mpr (dvd_refl b)

/-- Turn a finite congruence table into an ideal cover of all the naturals. -/
theorem covering_of_table {k N : ℕ} (t : Fin k → ℕ × ℕ)
    (hN : 0 < N)
    (hsize : ∀ i, 1 < (t i).2)
    (hdiv : ∀ i, (t i).2 ∣ N)
    (hdistinct : ∀ i j, (t i).2 = (t j).2 → i = j)
    (hcover : ∀ x : Fin N, ∃ i, x.val % (t i).2 = (t i).1)
    (hprime : ∀ i, Nat.Prime ((t i).2 + 1)) :
    ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
      c.moduli i = Ideal.span {p - 1} := by
  let c : StrictCoveringSystem ℕ := {
    ι := Fin k
    fintypeIndex := inferInstance
    residue := fun i => (t i).1
    moduli := fun i => Ideal.span {(t i).2}
    unionCovers := by
      apply Set.eq_univ_of_forall
      intro n
      obtain ⟨i, hi⟩ := hcover ⟨n % N, Nat.mod_lt n hN⟩
      change n % N % (t i).2 = (t i).1 at hi
      rw [Nat.mod_mod_of_dvd _ (hdiv i)] at hi
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      refine Set.mem_add.mpr ⟨(t i).1, rfl,
        (t i).2 * (n / (t i).2), ?_, ?_⟩
      · exact Ideal.mem_span_singleton.mpr ⟨n / (t i).2, rfl⟩
      · rw [← hi]
        exact Nat.mod_add_div n (t i).2
    ne_bot := by
      intro i hi
      change Ideal.span {(t i).2} = ⊥ at hi
      have hm : (t i).2 ∈ Ideal.span {(t i).2} :=
        Ideal.mem_span_singleton.mpr (dvd_refl _)
      rw [hi] at hm
      have hz : (t i).2 = 0 := by simpa using hm
      exact (ne_of_gt (lt_trans Nat.zero_lt_one (hsize i))) hz
    ne_top := by
      intro i hi
      change Ideal.span {(t i).2} = ⊤ at hi
      have hone : (1 : ℕ) ∈ Ideal.span {(t i).2} := by
        rw [hi]
        simp
      have hd : (t i).2 ∣ 1 := Ideal.mem_span_singleton.mp hone
      exact (not_le_of_gt (hsize i)) (Nat.le_of_dvd Nat.zero_lt_one hd)
    injective_moduli := by
      intro i j hij
      change Ideal.span {(t i).2} = Ideal.span {(t j).2} at hij
      exact hdistinct i j (Nat.dvd_antisymm
        (generator_dvd_of_span_eq hij) (generator_dvd_of_span_eq hij.symm))
  }
  refine ⟨c, ?_⟩
  change ∀ i : Fin k, ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧
    Ideal.span {(t i).2} = Ideal.span {p - 1}
  intro i
  refine ⟨(t i).2 + 1, hprime i, Nat.succ_le_succ (hsize i), ?_⟩
  rw [Nat.add_sub_cancel]

private def shortCover (i : Fin 11) : ℕ × ℕ :=
  match i.val with
  | 0 => (1, 2)
  | 1 => (2, 4)
  | 2 => (4, 6)
  | 3 => (8, 12)
  | 4 => (12, 18)
  | 5 => (24, 36)
  | 6 => (36, 72)
  | 7 => (8, 16)
  | 8 => (48, 96)
  | 9 => (96, 192)
  | _ => (0, 576)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- The natural-number variant allowing the modulus two. -/
theorem solution : ∃ c : StrictCoveringSystem ℕ, ∀ i, ∃ p, p.Prime ∧ 3 ≤ p ∧
    c.moduli i = Ideal.span {↑(p - 1)} := by
  apply covering_of_table (N := 576) shortCover
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Erdos273
