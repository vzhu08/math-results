import AstraLive.Paths

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

def classes (B : Values) (a : ℝ → ℕ) (i : ℕ) := B.filter fun x => a x = i

def same (u : ℕ → ℝ) (I : Tag) (B : Values) (a : ℝ → ℕ) :=
  I.biUnion fun i => hits (classes B a i) id (Set.range fun j => u i + u j)

theorem same_bound (u : ℕ → ℝ) (I : Tag) (B : Values) (a : ℝ → ℕ)
    (C : ℕ) (h : ∀ (D : Values) (z : ℝ),
      (hits D id (Set.range fun j => z + u j)).card^2 ≤ C*D.card^3) :
    (same u I B a).card ≤ (C+1)*cost B.card := by
  have hsum : ∑ i ∈ I, (classes B a i).card ≤ B.card := by
    unfold classes
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ i ∈ I, (C+1) * ((classes B a i).card * (B.card.sqrt+1)) := by
      apply sum_le_sum
      intro i _
      exact (root (h _ _)).trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt (card_filter_le _ _)) _)))
    _ ≤ _ := by
      rw [← mul_sum,← sum_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsum)

def inputs (u : ℕ → ℝ) (I : Tag) (v : ℝ) :=
  (I ×ˢ I).filter fun w => u w.1 + u w.2 = v

theorem all_sums (p : Scale q) (h : Growth u q) (I : Tag) (v : ℝ) :
    (inputs u I v).card ≤ 2*p.L := by
  let D := inputs u I v
  let A := D.filter fun w => w.1 ≤ w.2
  have ha : A.card ≤ p.L := by
    apply Lacunary.sums p h v
    intro r hr
    obtain ⟨he,hl⟩ := mem_filter.mp hr
    exact ⟨hl,by rw [add_comm]; exact (mem_filter.mp he).2⟩
  have sub : D ⊆ A ∪ A.image Prod.swap := by
    rintro ⟨i,j⟩ he
    obtain ⟨hm,hij⟩ := mem_filter.mp he
    rcases le_total i j with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hl⟩)
    refine mem_union_right _ (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨?_,hl⟩,rfl⟩)
    obtain ⟨hi,hj⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,by dsimp; rw [add_comm]; exact hij⟩
  have ht := (card_le_card sub).trans (card_union_le _ _)
  exact ht.trans (by rw [two_mul]; exact Nat.add_le_add ha (card_image_le.trans ha))

def outputs (u : ℕ → ℝ) (I : Tag) (E : Edges) :=
  E.biUnion fun e => (inputs u I (e.1+e.2)).image (fun r => u r.1 - e.1)

theorem outputs_le (p : Scale q) (h : Growth u q) (I : Tag) (E : Edges) :
    (outputs u I E).card ≤ 2*p.L*E.card := by
  apply card_biUnion_le.trans
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => card_image_le.trans (all_sums p h I _)

end
end FibSums.Charge
