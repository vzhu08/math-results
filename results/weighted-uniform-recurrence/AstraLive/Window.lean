import AstraLive.Project

namespace URec.Elim

open Set Finset
open scoped Classical
noncomputable section

def width (g h : ℕ → ℕ) (N : ℕ) :=
  N + (Finset.range (N+1)).sup g + N + (Finset.range (N+1)).sup h

def vars (D : ℕ) : Finset Index := Finset.range (D+1) ×ˢ Finset.univ

def crop (D : ℕ) (x : X) (j : ℕ) : V :=
  if j ≤ D then ((x (j,0),x (j,1)),(x (j,2),x (j,3))) else 0

def encode (z : Path) (i : Index) : ℝ :=
  if i.2 = 0 then (z i.1).1.1 else if i.2 = 1 then (z i.1).1.2
  else if i.2 = 2 then (z i.1).2.1 else (z i.1).2.2

theorem agreement (D : ℕ) (z : Path) (j : ℕ) (hj : j ≤ D) :
    crop D (encode z) j = z j := by
  simp [crop,hj,encode]

theorem window (w : W) (p : ℕ) (B g h : ℕ → ℕ) (N : ℕ) :
    let D := width g h N
    (∃ z ∈ box B, level w p g h N z) ↔
      ∃ x, (∀ j : Fin (D+1), dist (crop D x j.val) 0 ≤ (B j.val:ℝ)) ∧
        level w p g h N (crop D x) := by
  intro D
  constructor
  · rintro ⟨z,hB,h0,hgood,hbad⟩
    refine ⟨encode z,?_,?_,?_,?_⟩
    · intro j
      rw [agreement D z j.val (by omega)]
      exact hB j.val (Set.mem_univ _)
    · rwa [agreement D z 0 (by omega)]
    · intro q hq m hm
      obtain ⟨i,hi⟩ := hgood q hq m hm
      refine ⟨i,fun j => ?_⟩
      have hg : g q ≤ (Finset.range (N+1)).sup g := Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
      rw [agreement D z (m+i.val+j.val) (by unfold D width; omega),
          agreement D z j.val (by unfold D width; omega)]
      exact hi j
    · intro L hl i
      have hh : h L ≤ (Finset.range (N+1)).sup h := Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
      rw [agreement D z (h L+i.val) (by unfold D width; omega)]
      exact hbad L hl i
  rintro ⟨x,hx,hv⟩
  refine ⟨crop D x,?_,hv⟩
  intro j _
  change dist (crop D x j) 0 ≤ (B j:ℝ)
  by_cases hj : j ≤ D
  · exact hx ⟨j,by omega⟩
  simp [crop,hj]

theorem Cases.upTo {R : ℕ → Pred} {N : ℕ} {S : Finset Index}
    (h : ∀ i ≤ N, Cases S (R i)) :
    Cases S (fun w x => ∀ i ≤ N, R i w x) := by
  apply (Cases.each (R := fun i : Fin (N+1) => R i.val)
    (fun i => h _ (by omega))).congr
  intro w x
  exact ⟨fun hall i hi => hall ⟨i,by omega⟩,fun hall i => hall _ (by omega)⟩

end
end URec.Elim
