import AstraLive.Stars
import AstraLive.Close

namespace FibSums.Charge

open Finset Lacunary
open scoped Classical
noncomputable section

def eligible (u : ℕ → ℝ) (K : ℕ) (I : Tag) (a : ℝ) (e : ℕ × ℕ) :=
  e.1 ∈ I ∧ e.2 ∈ I ∧ e.1+K ≤ e.2 ∧ u e.1 + u e.2 = a

def tag (u : ℕ → ℝ) (K : ℕ) (I : Tag) (a : ℝ) : Tag :=
  if h : ∃ e, eligible u K I a e then {h.choose.1,h.choose.2} else ∅

def adj (B : Values) (g : ℝ → Tag) (x : ℝ) := B.filter fun y => g (x+y) ≠ ∅

variable {q : ℝ} {u : ℕ → ℝ} {I : Tag}

theorem decode (p : Scale q) (hu : Growth u q) {i j : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hg : i+p.K ≤ j) :
    tag u p.K I (u i + u j) = {i,j} := by
  have h : ∃ e, eligible u p.K I (u i+u j) e := ⟨(i,j),hi,hj,hg,rfl⟩
  rw [tag,dite_eq_left h]
  obtain ⟨_,_,hs,he⟩ := h.choose_spec
  obtain ⟨ha,hb⟩ := label p hu _ _ _ _ hs hg (Or.inl (by linarith))
  rw [ha,hb]

theorem decode' (p : Scale q) (hu : Growth u q) {i j : ℕ}
    (hi : i ∈ I) (hj : j ∈ I) (hg : i+p.K ≤ j ∨ j+p.K ≤ i) :
    tag u p.K I (u i + u j) = {i,j} := by
  rcases hg with h|h
  · exact decode p hu hi hj h
  rw [add_comm,decode p hu hj hi h,pair_comm]

theorem tag_spec (p : Scale q) (u : ℕ → ℝ) {a : ℝ} (he : tag u p.K I a ≠ ∅) :
    let E := tag u p.K I a
    E ⊆ I ∧ E.card = 2 ∧ Far p.K E ∧ ∑ i ∈ E, u i = a := by
  unfold tag at *
  split at he
  next h =>
    rw [dite_eq_left h]
    obtain ⟨hi,hj,hg,ha⟩ := h.choose_spec
    have hlt : h.choose.1 < h.choose.2 := by have := p.gap; omega
    have ne := hlt.ne
    have hc : ({h.choose.1,h.choose.2} : Tag).card = 2 := by simp [ne]
    refine ⟨insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩,hc,
      ⟨hc.le,?_⟩,by simp [ne,ha]⟩
    intro i hi' j hj'
    simp only [mem_insert,mem_singleton] at hi' hj'
    omega
  exact False.elim (he rfl)

theorem choose_tag (p : Scale q) (u : ℕ → ℝ) (ne : I.Nonempty) (B : Values) (x : ℝ) :
    let g := tag u p.K I
    let D := adj B g x
    let f := fun y => g (x+y)
    ∃ i ∈ I, (missed D f i).card^2 ≤ 8*(paths D f).card + 256 := by
  let g := tag u p.K I
  have spec (y) (hy : y ∈ adj B g x) := tag_spec p u (I := I) (a := x+y) (mem_filter.mp hy).2
  apply best_star ne (fun y hy => (spec y hy).1) (fun y hy => (spec y hy).2.1)
  intro a ha b hb e
  change g (x+a) = g (x+b) at e
  have ha' : ∑ i ∈ g (x+a), u i = x+a := (spec a ha).2.2.2
  have hb' : ∑ i ∈ g (x+b), u i = x+b := (spec b hb).2.2.2
  rw [e] at ha'
  linarith

end
end FibSums.Charge
