import AstraLive.Base
import AstraLive.Extension
import AstraLive.Motion

noncomputable section
open Propelinear
namespace BinaryCube

private theorem linked (i : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 4+i ∧ Nonempty (Link I) := by
  classical
  induction i with
  | zero => exact ⟨Fin 4,inferInstance,Fintype.card_fin 4,⟨base⟩⟩
  | succ i ih =>
    obtain ⟨I,fi,hi,⟨D⟩⟩ := ih
    let _ := fi
    exact ⟨Option I,inferInstance,by rw [Fintype.card_option,hi]; omega,⟨D.extend⟩⟩

variable {I : Type} [Fintype I]

private def motion (P : Rule I) (x : Vec I) : Motion I :=
  ⟨x,Equiv.ofBijective (P.p x) (by
    have hi : Function.Injective (P.p x) := fun _ _ => P.inj x _ _
    exact ⟨hi,Finite.injective_iff_surjective.mp hi⟩)⟩

private theorem closed (P : Rule I) (x y : Vec I) :
    ∃ z, motion P z = motion P x * motion P y :=
  ⟨mix x (P.p x) y,Motion.ext rfl (Equiv.Perm.ext (P.compose x y))⟩

theorem regular (n : ℕ) (hn : 4 ≤ n) :
    ∃ C D : Subgroup (Motion (Fin n)), freeAt (origin (Fin n)) C ∧ freeAt (origin (Fin n)) D ∧
      Nat.card C = 2^n ∧ Nat.card D = 2^n ∧ C ⊓ D = ⊥ := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨I,fi,hI,⟨D⟩⟩ := linked i
  let _ := fi
  let e := Fintype.equivOfCardEq (α := I) (β := Fin n) (by rw [Fintype.card_fin,hI,hi])
  obtain ⟨C,hc,sc,mc⟩ := realize e (motion D.L) (fun _ _ h => h) (closed D.L)
  obtain ⟨E,he,se,me⟩ := realize e (motion D.R) (fun _ _ h => h) (closed D.R)
  have hcard : Nat.card (Vec I) = 2^n := by rw [vector_count,hI,hi]
  refine ⟨C,E,hc,he,sc.trans hcard,se.trans hcard,le_bot_iff.mp ?_⟩
  intro g hg
  obtain ⟨x,hx⟩ := (mc g).mp hg.1
  obtain ⟨y,hy⟩ := (me g).mp hg.2
  have hxy : x = y := by
    funext j
    have hv := congrArg (fun m : Motion (Fin n) => m.v (e j)) (hx.trans hy.symm)
    simpa only [index_vec,motion] using hv
  subst y
  have hz : ∀ j, x j = false := by
    apply D.sep x
    intro j
    have ht := congrArg (fun m : Motion (Fin n) => m.p (e j)) (hx.trans hy.symm)
    apply e.injective
    exact (index_perm e (motion D.L x) j).symm.trans
      (ht.trans (index_perm e (motion D.R x) j))
  rw [Subgroup.mem_bot]
  apply hc g hg.1 1 C.one_mem
  rw [one_smul,orbit,← hx]
  funext j
  exact hz (e.symm j)

end BinaryCube
