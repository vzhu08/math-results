import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

theorem WalshWidth.projected_support
    {K I : Type*} [Field K] [Fintype I] [DecidableEq I] {n : ℕ}
    (pos : Fin n → Equiv.Perm I)
    (sep : ∀ j, Function.Injective (fun i => pos i j))
    (V : Submodule K (I → K))
    (A D : Finset I)
    (disj : Disjoint A D)
    (detect : ∀ f ∈ V, (∀ x ∈ D, f x = 0) → ∀ x, x ∉ A → f x = 0)
    (S : Fin n → Finset I)
    (pivot : ∀ i j, pos i j ∈ S i →
      ∃ f ∈ V, f (pos i j) ≠ 0 ∧
        ∀ x, f x ≠ 0 → ∃ h : Fin n, h ≤ i ∧ pos h j = x) :
    ∑ i : Fin n, max A.card (S i).card ≤ n * (A.card + D.card) := by
  classical
  let hits (T : Fin n → Finset I) (j : I) :=
    Finset.univ.filter fun i => pos i j ∈ T i
  have count (T : Fin n → Finset I) : (∑ j, (hits T j).card) = ∑ i, (T i).card := by
    simp only [hits, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.sum_comp (pos i) (fun x => if x ∈ T i then (1 : ℕ) else 0)]
    rw [← Finset.card_filter]
    simp
  let outside (i : Fin n) := S i \ A
  let targets (_ : Fin n) := D
  have bound (j : I) : (hits outside j).card ≤ (hits targets j).card := by
    let X := hits outside j
    let Y := hits targets j
    have hx (i : ↥X) : pos i.val j ∈ S i.val ∧ pos i.val j ∉ A :=
      Finset.mem_sdiff.mp (Finset.mem_filter.mp i.property).2
    let h (i : ↥X) := pivot i.val j (hx i).1
    let f : ↥X → I → K := fun i => Classical.choose (h i)
    have hf (i : ↥X) : f i ∈ V ∧ f i (pos i.val j) ≠ 0 ∧
        ∀ x, f i x ≠ 0 → ∃ t : Fin n, t ≤ i.val ∧ pos t j = x :=
      Classical.choose_spec (h i)
    let g (i : ↥X) (t : ↥Y) := f i (pos t.val j)
    have hlin : LinearIndependent K g := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hzero
      let F := ∑ i : ↥X, c i • f i
      have hmem : F ∈ V := V.sum_mem fun i _ => V.smul_mem _ (hf i).1
      have hd (x : I) (hxd : x ∈ D) : F x = 0 := by
        by_cases he : ∃ t : Fin n, pos t j = x
        · obtain ⟨t,rfl⟩ := he
          have ht : t ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxd⟩
          have hz := congrFun hzero ⟨t,ht⟩
          simpa only [F,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,g] using hz
        · unfold F
          rw [Finset.sum_apply]
          apply Finset.sum_eq_zero
          intro i _
          have hfx : f i x = 0 := by
            by_contra hn
            obtain ⟨t,_,ht⟩ := (hf i).2.2 _ hn
            exact he ⟨t,ht⟩
          rw [Pi.smul_apply,hfx,smul_zero]
      intro k
      by_contra hnk
      let Z := Finset.univ.filter fun i : ↥X => c i ≠ 0
      obtain ⟨i,hi,he⟩ := Z.exists_mem_eq_sup
        ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnk⟩⟩ (fun i => i.val.val)
      have hfi := detect _ hmem hd _ (hx i).2
      unfold F at hfi
      rw [Finset.sum_apply,Finset.sum_eq_single i] at hfi
      · rw [Pi.smul_apply, smul_eq_mul] at hfi
        exact mul_ne_zero (Finset.mem_filter.mp hi).2 (hf i).2.1 hfi
      · intro b _ hbi
        rw [Pi.smul_apply,smul_eq_mul]
        by_cases hcb : c b = 0
        · rw [hcb,zero_mul]
        have hb : b ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcb⟩
        have hle : b.val.val ≤ i.val.val :=
          (Finset.le_sup (f := fun t : ↥X => t.val.val) hb).trans_eq he
        have hz : f b (pos i.val j) = 0 := by
          by_contra hn
          obtain ⟨t,ht,hpos⟩ := (hf b).2.2 _ hn
          have ht' : t = i.val := sep j hpos
          rw [ht'] at ht
          exact hbi (Subtype.ext (le_antisymm (show b.val ≤ i.val from hle) ht))
        rw [hz,mul_zero]
      · exact fun h => False.elim (h (Finset.mem_univ i))
    have hc := hlin.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hc
    exact hc
  have total := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)
  rw [count,count] at total
  calc
    _ ≤ ∑ i, (A.card + (outside i).card) := by
      apply Finset.sum_le_sum
      intro i _
      have ht := Finset.card_sdiff_add_card_inter (S i) A
      have hc := Finset.card_le_card (show S i ∩ A ⊆ A from Finset.inter_subset_right)
      unfold outside
      omega
    _ = (∑ _i : Fin n, A.card) + ∑ i, (outside i).card := Finset.sum_add_distrib
    _ ≤ (∑ _i : Fin n, A.card) + ∑ i, (targets i).card := Nat.add_le_add_left total _
    _ = _ := by simp [targets,Nat.mul_add]
