import AstraLive.Tags
import AstraLive.Shifts

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

def disjointPaths (B : Values) (g : ℝ → Tag) (x : ℝ) :=
  paths (adj B g x) (fun y => g (x+y))

private theorem path_bound (p : Scale q) (hu : Growth u q) (I : Tag) (B : Values)
    (e : ℝ × ℝ) :
    (B.filter fun x => e ∈ disjointPaths B (tag u p.K I) x).card ≤ p.L^4 := by
  let g := tag u p.K I
  let A := B.filter fun x => e ∈ disjointPaths B g x
  let f (x : ℝ) : Rep := (g (x+e.1),g (x+e.2))
  have rep (x) (hx : x ∈ A) : Signed u p.K (e.1-e.2) (f x) ∧
      (f x).1.card + (f x).2.card = 4 ∧ ∑ i ∈ (f x).1, u i = x+e.1 := by
    obtain ⟨hm,hd⟩ := mem_filter.mp (mem_filter.mp hx).2
    obtain ⟨hy,hz⟩ := mem_product.mp hm
    obtain ⟨_,ha,hs,he⟩ := tag_spec p u (I := I) (a := x+e.1) (mem_filter.mp hy).2
    obtain ⟨_,hb,ht,he'⟩ := tag_spec p u (I := I) (a := x+e.2) (mem_filter.mp hz).2
    refine ⟨⟨hs,ht,hd,?_⟩,?_,he⟩
    · dsimp only [f,g]; rw [he,he']; ring
    dsimp only [f,g]; rw [ha,hb]
  have hi : Set.InjOn f ↑A := by
    intro x hx y hy he
    have hh := (rep x hx).2.2
    rw [he] at hh
    linarith [(rep y hy).2.2]
  change A.card ≤ _
  rw [← card_image_iff.mpr hi]
  apply signed_bound p hu 4 (e.1-e.2)
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact ⟨(rep x hx).1,(rep x hx).2.1⟩

theorem all_paths (p : Scale q) (hu : Growth u q) (I : Tag) (B : Values) :
    ∑ x ∈ B, (disjointPaths B (tag u p.K I) x).card ≤ p.L^4 * B.card^2 := by
  let g := tag u p.K I
  have e (x) : (disjointPaths B g x).card =
      ∑ w ∈ B ×ˢ B, if w ∈ disjointPaths B g x then 1 else 0 := by
    rw [← card_filter]
    congr 1
    apply Eq.symm
    ext w
    rw [mem_filter]
    refine and_iff_right_of_imp fun hw => ?_
    obtain ⟨hy,hz⟩ := mem_product.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hz).1⟩
  change ∑ x ∈ B, (disjointPaths B g x).card ≤ _
  simp_rw [e]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ B ×ˢ B, p.L^4 := by
      apply sum_le_sum
      intro w _
      rw [← card_filter]
      exact path_bound p hu I B w
    _ = _ := by simp [sq,mul_comm]

def misses (B : Values) (g : ℝ → Tag) (a : ℝ → ℕ) :=
  (B ×ˢ B).filter fun e => g (e.1+e.2) ≠ ∅ ∧ a e.1 ∉ g (e.1+e.2)

theorem assignment (p : Scale q) (hu : Growth u q) (I : Tag) (ne : I.Nonempty) (B : Values) :
    ∃ a : ℝ → ℕ, (∀ x, a x ∈ I) ∧
      (misses B (tag u p.K I) a).card ≤ (8*p.L^4 + 256 + 1)*cost B.card := by
  let g := tag u p.K I
  choose a ha he using fun x => choose_tag p u ne B x
  let d (x : ℝ) := (missed (adj B g x) (fun y => g (x+y)) (a x)).card
  have e : (misses B g a).card = ∑ x ∈ B, d x := by
    rw [misses,card_filter,sum_product]
    simp only [d,missed,adj,filter_filter,card_filter]
  have ht : ∑ x ∈ B, d x ^ 2 ≤ 8*(p.L^4 * B.card^2) + B.card * 256 := by
    apply (sum_le_sum (s := B) fun x _ => he x).trans
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (all_paths p hu I B)) _
  refine ⟨a,ha,root ?_⟩
  rw [e]
  have hsq : B.card ≤ B.card^2 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ B.card * ∑ x ∈ B, d x ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℕ)) d
    _ ≤ B.card * (8*(p.L^4 * B.card^2) + B.card^2 * 256) :=
      Nat.mul_le_mul_left _ (ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsq) _))
    _ = _ := by ring

end
end FibSums.Charge
