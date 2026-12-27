import AstraLive.Defs

open Finset
open scoped Classical
noncomputable section
namespace CommutingTransformations

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Two equal powers can be advanced by the same amount. A positive
multiple of the period beyond the first repetition is idempotent. -/
private theorem periodic_power (f : X → X) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, f^[n] (f^[n] x) = f^[n] x := by
  have hr : ∃ i j : ℕ, i < j ∧ f^[i] = f^[j] := by
    by_contra hn
    let g : Fin (Fintype.card (X → X) + 1) → (X → X) := fun i => f^[i.val]
    have hi : Function.Injective g := by
      intro u v he
      apply Fin.ext
      rcases lt_trichotomy u.val v.val with h | h | h
      · exact False.elim (hn ⟨_,_,h,he⟩)
      · exact h
      · exact False.elim (hn ⟨_,_,h,he.symm⟩)
    have h := Fintype.card_le_of_injective g hi
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨i,j,hij,he⟩ := hr
  let d := j-i
  have hd : 0 < d := by unfold d; omega
  have he' : f^[i+d] = f^[i] := by rw [show i+d=j by unfold d; omega,he]
  have hstep (m : ℕ) (hm : i ≤ m) : f^[m+d] = f^[m] := by
    rw [show m+d = m-i+(i+d) by omega, Function.iterate_add, he',
      ← Function.iterate_add, Nat.sub_add_cancel hm]
  have hmany (m k : ℕ) (hm : i ≤ m) : f^[m+k*d] = f^[m] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc, hstep _ (by omega), ih]
  let n := (i+1)*d
  have hn : i+1 ≤ n := Nat.le_mul_of_pos_right _ hd
  refine ⟨n, by omega, fun x => ?_⟩
  have heq : f^[n+n] = f^[n] := hmany n (i+1) (by omega)
  rw [Function.iterate_add] at heq
  exact congrFun heq x

def ProperRetraction (M : Finset (X → X)) :=
  ∃ e ∈ M, (∀ x, e (e x) = e x) ∧
    2 ≤ (univ.image e).card ∧ (univ.image e).card < Fintype.card X

theorem common_sink (M : Finset (X → X)) (hM : Comm M) (hc : Closed M) (hi : id ∈ M)
    (hno : ¬ProperRetraction M) (hN : ∃ f ∈ M, ¬Function.Bijective f)
    (ne : Nonempty X) :
    ∃ z : X, (∀ f ∈ M, f z = z) ∧
      (∀ f ∈ M, ¬Function.Bijective f → ∀ x, f x = x → x = z) := by
  obtain ⟨a⟩ := ne
  have hconst (f : X → X) (hf : f ∈ M) (hnb : ¬Function.Bijective f) :
      ∃ e ∈ M, (∀ x, e x = e a) ∧ (∀ x, f x = x → e x = x) := by
    obtain ⟨n,hn,hee⟩ := periodic_power f
    have hm (k : ℕ) : f^[k] ∈ M := by
      induction k with
      | zero => exact hi
      | succ k ih => rw [Function.iterate_succ]; exact hc _ ih _ hf
    have hlt : (univ.image f^[n]).card < Fintype.card X := by
      by_contra! h
      have he := eq_of_subset_of_card_le (subset_univ (univ.image f^[n])) (by rwa [card_univ])
      have hs : Function.Surjective f^[n] := by
        intro x
        have hx : x ∈ univ.image f^[n] := he.symm ▸ mem_univ x
        obtain ⟨y,_,h⟩ := mem_image.mp hx
        exact ⟨y,h⟩
      apply hnb
      cases n with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ'] at hs
        exact Finite.surjective_iff_bijective.mp hs.of_comp
    have hone : (univ.image f^[n]).card ≤ 1 := by
      by_contra! h
      exact hno ⟨_,hm n,hee,h,hlt⟩
    exact ⟨_,hm n,fun x => card_le_one.mp hone _ (mem_image_of_mem _ (mem_univ x))
      _ (mem_image_of_mem _ (mem_univ a)), fun x hx => Function.iterate_fixed hx n⟩
  obtain ⟨f,hf,hnf⟩ := hN
  obtain ⟨e,he,ha,_⟩ := hconst f hf hnf
  have hz (g : X → X) (hg : g ∈ M) : g (e a) = e a :=
    (congrFun (hM g hg e he) a).trans (ha (g a))
  refine ⟨e a,hz,?_⟩
  intro g hg hng x hx
  obtain ⟨p,hp,ht,hfix⟩ := hconst g hg hng
  exact (hfix x hx).symm.trans ((ht x).trans ((ht (e a)).symm.trans (hz p hp)))

end CommutingTransformations
