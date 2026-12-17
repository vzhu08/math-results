import AstraLive.Endpoints

namespace URec.Elim

open Set Finset
open scoped Classical
noncomputable section

abbrev Index := ℕ × Fin 4
abbrev X := Index → ℝ
abbrev Row := W → X → ℝ
abbrev Pred := W → X → Prop

inductive Aff (S : Finset Index) : Row → Prop
  | par {a} : Poly a → Aff S (fun w _ => a w)
  | var {i} : i ∈ S → Aff S (fun _ x => x i)
  | add {f g} : Aff S f → Aff S g → Aff S (fun w x => f w x + g w x)
  | sub {f g} : Aff S f → Aff S g → Aff S (fun w x => f w x - g w x)
  | mul {a f} : Poly a → Aff S f → Aff S (fun w x => a w * f w x)

theorem Aff.closed {f : Row} (h : Aff ∅ f) :
    ∃ a, Poly a ∧ ∀ w x, f w x = a w := by
  induction h with
  | par h => exact ⟨_,h,fun _ _ => rfl⟩
  | var h => simp at h
  | add _ _ ih jh =>
    obtain ⟨_,a,e⟩ := ih
    obtain ⟨_,b,d⟩ := jh
    exact ⟨_,a.add b,fun w x => by simp only [e,d]⟩
  | sub _ _ ih jh =>
    obtain ⟨_,a,e⟩ := ih
    obtain ⟨_,b,d⟩ := jh
    exact ⟨_,a.sub b,fun w x => by simp only [e,d]⟩
  | mul h _ ih =>
    obtain ⟨_,a,e⟩ := ih
    exact ⟨_,h.mul a,fun w x => by simp only [e]⟩

theorem Aff.split {S : Finset Index} {i : Index} {f : Row} (h : Aff (insert i S) f) :
    ∃ a b, Poly a ∧ Aff S b ∧
      ∀ w x t, f w (Function.update x i t) = a w * t + b w x := by
  induction h with
  | par h =>
    exact ⟨_,_,Poly.zero,.par h,fun _ _ _ => by simp⟩
  | @var j h =>
    by_cases he : j = i
    · subst j
      exact ⟨_,_,Poly.one,.par Poly.zero,fun _ _ _ => by simp⟩
    exact ⟨_,_,Poly.zero,.var ((mem_insert.mp h).resolve_left he),
      fun _ _ _ => by simp [he]⟩
  | add _ _ ih jh =>
    obtain ⟨_,_,a,b,e⟩ := ih
    obtain ⟨_,_,c,d,h⟩ := jh
    exact ⟨_,_,a.add c,b.add d,fun w x t => by simp only [e,h]; ring⟩
  | sub _ _ ih jh =>
    obtain ⟨_,_,a,b,e⟩ := ih
    obtain ⟨_,_,c,d,h⟩ := jh
    exact ⟨_,_,a.sub c,b.sub d,fun w x t => by simp only [e,h]; ring⟩
  | mul h _ ih =>
    obtain ⟨_,_,a,b,e⟩ := ih
    exact ⟨_,_,h.mul a,.mul h b,fun w x t => by simp only [e]; ring⟩

/-- A finite disjunction of systems, with a parameter condition on each system. -/
inductive Cases (S : Finset Index) : Pred → Prop
  | system {ι : Type} [Finite ι] {p : W → Prop} {f : ι → Row} :
      Signs p → (∀ i, Aff S (f i)) → Cases S (fun w x => p w ∧ ∀ i, f i w x ≤ 0)
  | either {P Q} : Cases S P → Cases S Q → Cases S (fun w x => P w x ∨ Q w x)

namespace Cases

variable {S : Finset Index} {P Q : Pred}

theorem congr (h : Cases S P) (e : ∀ w x, P w x ↔ Q w x) : Cases S Q :=
  (funext fun w => funext fun x => propext (e w x) : P = Q) ▸ h

theorem guard {p} (h : Signs p) : Cases S (fun w _ => p w) := by
  exact (system (ι := Empty) (f := fun _ => 0) h (fun i => i.elim)).congr
    (by simp)

theorem top : Cases S (fun _ _ => True) := guard Signs.top

theorem le {f g} (h : Aff S f) (k : Aff S g) :
    Cases S (fun w x => f w x ≤ g w x) := by
  exact (system (ι := Unit) (f := fun _ w x => f w x - g w x)
    Signs.top (fun _ => h.sub k)).congr (by simp)

private theorem pair {ι : Type} [Finite ι] {p : W → Prop} {f : ι → Row}
    (hp : Signs p) (hf : ∀ i, Aff S (f i)) (k : Cases S Q) :
    Cases S (fun w x => (p w ∧ ∀ i, f i w x ≤ 0) ∧ Q w x) := by
  induction k with
  | @system κ inst q g hq hg =>
    have a (i : ι ⊕ κ) : Aff S (Sum.elim f g i) := by
      cases i with
      | inl i => exact hf i
      | inr i => exact hg i
    apply (system (hp.conj hq) a).congr
    intro w x
    simp only [Sum.forall,Sum.elim_inl,Sum.elim_inr]
    tauto
  | either _ _ ih jh => exact (ih.either jh).congr (by simp [and_or_left])

theorem both (h : Cases S P) (k : Cases S Q) : Cases S (fun w x => P w x ∧ Q w x) := by
  induction h with
  | system hp hf => exact pair hp hf k
  | either _ _ ih jh => exact (ih.either jh).congr (by simp [or_and_right])

theorem each {ι : Type} [Finite ι] {R : ι → Pred} (h : ∀ i, Cases S (R i)) :
    Cases S (fun w x => ∀ i, R i w x) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Cases S (fun w x => ∀ i ∈ s, R i w x) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (top (S := S))
  | @insert i s _ ih => simpa using (h i).both ih

theorem some {ι : Type} [Finite ι] {R : ι → Pred} (h : ∀ i, Cases S (R i)) :
    Cases S (fun w x => ∃ i, R i w x) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Cases S (fun w x => ∃ i ∈ s, R i w x) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (guard (S := S) Signs.top.neg)
  | @insert i s _ ih => simpa using (h i).either ih

end Cases
end
end URec.Elim
