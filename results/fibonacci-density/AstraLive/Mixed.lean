import AstraLive.Fibers

namespace FibSums.Gap

open Finset Lacunary Charge
open scoped Classical
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

def suspect (u : ℕ → ℝ) (K : ℕ) (B : Values) :=
  let H := hits B Neg.neg (close u K)
  H ∪ H.image Prod.swap

abbrev Input := ℕ × ℝ
def outer (e : Input × Input) := (e.1.2,e.2.2)
def idx (e : Input × Input) := (e.1.1,e.2.1)
def value (u : ℕ → ℝ) (x : Input) := u x.1 - x.2

private theorem fiber (p : Scale q) (hu : Growth u q) (I : Tag) (B : Values)
    (w : ℝ × ℝ) (hw : w ∈ B ×ˢ B) :
    ((collisions (I ×ˢ B) (value u)).filter (fun e => outer e = w)).card ≤
      1 + if w ∈ suspect u p.K B then p.L else 0 := by
  let D := (collisions (I ×ˢ B) (value u)).filter (fun e => outer e = w)
  have info (e) (he : e ∈ D) :
      outer e = w ∧ dif u (idx e) = w.1-w.2 ∧ w.1-w.2 ≠ 0 := by
    obtain ⟨hm,ha⟩ := mem_filter.mp he
    obtain ⟨_,hne,hv⟩ := mem_filter.mp hm
    rw [← ha]
    refine ⟨rfl,?_,?_⟩
    · simp only [outer,idx,dif,value] at *
      linarith
    simp only [outer,value] at *
    intro h
    apply hne
    exact Prod.ext ((monotone p hu).injective (by linarith)) (by linarith)
  have hi : Set.InjOn idx ↑D := by
    rintro ⟨⟨i,x⟩,⟨j,y⟩⟩ hx ⟨⟨k,a⟩,⟨l,b⟩⟩ hy e
    have h := (info _ hx).1.trans (info _ hy).1.symm
    simp only [idx,outer,Prod.mk.injEq] at e h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨rfl,rfl⟩ := e
    rfl
  change D.card ≤ _
  rw [← card_image_iff.mpr hi]
  have rel (r) (hr : r ∈ D.image idx) : dif u r = w.1-w.2 ∧ w.1-w.2 ≠ 0 := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    exact (info e he).2
  split
  next h =>
    rcases (D.image idx).eq_empty_or_nonempty with e|⟨r,hr⟩
    · simp [e]
    exact (multiplicity p hu _ (rel r hr).2 _ (fun t ht => (rel t ht).1)).trans
      (Nat.le_add_left _ _)
  next h =>
    have far (r) (hr : r ∈ D.image idx) :
        r.1+p.K ≤ r.2 ∨ r.2+p.K ≤ r.1 := by
      have e : u r.1 - u r.2 = w.1-w.2 := (rel r hr).1
      by_contra! nh
      rcases lt_trichotomy r.1 r.2 with hl|hl|hl
      · have hc : w.2 + -w.1 ∈ close u p.K :=
          ⟨r.1,r.2,hl.le,nh.1,Or.inr ⟨hl,by linarith⟩⟩
        exact h (mem_union_right _ (mem_image.mpr
          ⟨w.swap,mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hw).symm,hc⟩,Prod.swap_swap _⟩))
      · rw [hl] at e
        exact (rel r hr).2 (by linarith)
      have hc : w.1 + -w.2 ∈ close u p.K :=
        ⟨r.2,r.1,hl.le,nh.2,Or.inr ⟨hl,by linarith⟩⟩
      exact h (mem_union_left _ (mem_filter.mpr ⟨hw,hc⟩))
    apply card_le_one_iff.mpr
    intro a b ha hb
    have e := far_unique p hu _ _ _ _ (far a ha) (far b hb)
      ((rel a ha).1.trans (rel b hb).1.symm)
    exact Prod.ext e.1 e.2

theorem mixed (p : Scale q) :
    ∃ C : ℕ, ∀ u, Growth u q → ∀ (I : Tag) (B : Values),
      2*(I.card*B.card) ≤ 2*(diff (I.image u) B).card + B.card^2 + C*cost B.card := by
  obtain ⟨C,hc⟩ := close_labels p.growth p.K
  refine ⟨2*(C+1)*p.L,fun u hu I B => ?_⟩
  let A := I ×ˢ B
  let R := collisions A (value u)
  let E := suspect u p.K B
  have he : E.card ≤ 2*((C+1)*cost B.card) := by
    have hi := root (hc u hu B Neg.neg neg_injective)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hi (card_image_le.trans hi))
  have sub : A.image (value u) ⊆ diff (I.image u) B := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hv
    obtain ⟨hi,hb⟩ := mem_product.mp hr
    exact mem_image.mpr ⟨(u r.1,r.2),mem_product.mpr ⟨mem_image_of_mem _ hi,hb⟩,rfl⟩
  have onto : Set.MapsTo outer ↑R ↑(B ×ˢ B) := by
    intro e hr
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp hr).1
    exact mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩
  have up : R.card ≤ B.card^2 + 2*(C+1)*p.L*cost B.card := by
    rw [card_eq_sum_card_fiberwise onto]
    apply (sum_le_sum (s := B ×ˢ B) fun w hw => fiber p hu I B w hw).trans
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_product,← sq,← sum_filter,sum_const,
      smul_eq_mul]
    apply Nat.add_le_add_left
    have hf : ((B ×ˢ B).filter fun x => x ∈ E).card ≤ E.card :=
      card_le_card fun _ hm => (mem_filter.mp hm).2
    exact (Nat.mul_le_mul_right _ (hf.trans he)).trans_eq (by ring)
  have h := twice A (value u)
  change 2*A.card ≤ 2*(A.image (value u)).card + R.card at h
  have hi := card_le_card sub
  rw [show A.card = _ from card_product I B] at h
  omega

end
end FibSums.Gap
