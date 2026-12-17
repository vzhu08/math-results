import AstraLive.Forms

namespace URec.Elim

open Set Finset
open scoped Classical
noncomputable section

namespace Cases

variable {S : Finset Index} {P : Pred}

theorem base (h : Cases ∅ P) : Signs (fun w => ∃ x, P w x) := by
  induction h with
  | system hp hf =>
    choose a ha he using fun i => (hf i).closed
    apply (hp.conj (Signs.each (fun i => Signs.le (ha i) Poly.zero))).congr
    intro w
    simp only [he]
    simp
  | either _ _ ih jh =>
    exact (ih.disj jh).congr (fun _ => exists_or.symm)

theorem project {i : Index} (h : Cases (insert i S) P) :
    Cases S (fun w x => ∃ t, P w (Function.update x i t)) := by
  induction h with
  | @system ι inst p f hp hf =>
    choose a b ha hb he using fun j => (hf j).split
    have single (j : ι) :
        Cases S (fun w x => a j w = 0 → b j w x ≤ 0) := by
      have h := ((Signs.le (ha j) Poly.zero).conj (Signs.le Poly.zero (ha j))).neg
      apply ((guard h).either (le (hb j) (.par Poly.zero))).congr
      intro w x
      rw [← le_antisymm_iff,imp_iff_not_or]
    have cross (j k : ι) : Cases S (fun w x =>
        a j w < 0 → 0 < a k w → a k w * b j w x ≤ a j w * b k w x) := by
      have h := ((Signs.lt (ha j) Poly.zero).conj (Signs.lt Poly.zero (ha k))).neg
      apply ((guard h).either (le (.mul (ha k) (hb j)) (.mul (ha j) (hb k)))).congr
      intro w x
      rw [← imp_iff_not_or,and_imp]
    apply ((guard hp).both ((each single).both (each fun j => each (cross j)))).congr
    intro w x
    simp only [he,exists_and_left]
    exact and_congr_right fun _ => (endpoints (fun j => a j w) (fun j => b j w x)).symm
  | either _ _ ih jh =>
    exact (ih.either jh).congr (fun _ _ => exists_or.symm)

theorem eliminate (h : Cases S P) : Signs (fun w => ∃ x, P w x) := by
  induction S using Finset.induction_on generalizing P with
  | empty => exact base h
  | @insert i S hi ih =>
    apply (ih h.project).congr
    intro w
    constructor
    · rintro ⟨x,t,hx⟩
      exact ⟨_,hx⟩
    rintro ⟨x,hx⟩
    exact ⟨x,x i,by simpa using hx⟩

end Cases
end
end URec.Elim
