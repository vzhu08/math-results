import AstraLive.Motion

noncomputable section
open Propelinear
namespace BinaryCube

def Pure {I : Type} (C : Subgroup (Motion I)) := ∀ g ∈ C, g.p = 1

namespace Matching

private abbrev Space (r t w : ℕ) := (Fin r × Bool) ⊕ (Fin t ⊕ Fin w)
private abbrev Data (r t : ℕ) := Vec (Fin r) × Vec (Fin t)

variable {r t w : ℕ}

private def bits (x : Data r t) : Vec (Space r t w)
  | .inl (i,_) => x.1 i
  | .inr (.inl i) => x.2 i
  | .inr (.inr _) => false

private def swap (x : Vec (Fin r)) : Space r t w → Space r t w
  | .inl (i,b) => .inl (i,b ^^ x i)
  | .inr i => .inr i

private theorem twice (x : Vec (Fin r)) (a : Space r t w) : swap x (swap x a) = a := by
  rcases a with ⟨i,b⟩|a
  · simp [swap]
  rfl

private def word (w : ℕ) (x : Data r t) : Motion (Space r t w) :=
  ⟨bits x,⟨swap x.1,swap x.1,twice x.1,twice x.1⟩⟩

private theorem inj : Function.Injective (fun x : Data r t => (word w x).v) := by
  intro x y he
  exact Prod.ext (funext fun i => congrFun he (.inl (i,false)))
    (funext fun i => congrFun he (.inr (.inl i)))

private theorem closed (x y : Data r t) : ∃ z, word w z = word w x * word w y := by
  let z : Data r t := (fun i => x.1 i ^^ y.1 i,fun i => x.2 i ^^ y.2 i)
  refine ⟨z, Motion.ext ?_ ?_⟩
  · funext j
    change bits z j = (bits x j ^^ bits y (swap x.1 j))
    rcases j with ⟨i,b⟩|(a|a) <;> rfl
  apply Equiv.Perm.ext
  intro j
  change swap z.1 j = swap y.1 (swap x.1 j)
  rcases j with ⟨i,b⟩|a
  · simp [swap,z]
  rfl

private theorem kernel {n : ℕ} (e : Space r t w ≃ Fin n) (x : Data r t)
    (h : (changeIndex e (word w x)).p = 1) : x.1 = origin _ := by
  funext i
  have he := index_perm e (word w x) (.inl (i,false))
  rw [h] at he
  have hs := e.injective he
  change (Sum.inl (i,false) : Space r t w) = Sum.inl (i,false ^^ x.1 i) at hs
  simpa [origin] using (congrArg Prod.snd (Sum.inl.inj hs)).symm

theorem add_one (n k r : ℕ) (hr : r ≤ k) (hk : k+r ≤ n) :
    ∃ D : Subgroup (Motion (Fin n)), freeAt (origin (Fin n)) D ∧ Nat.card D = 2^k ∧
      ∀ C : Subgroup (Motion (Fin n)), Pure C → Nat.card ↥(C ⊓ D) ≤ 2^(k-r) := by
  let t := k-r
  let w := n-(k+r)
  let e := Fintype.equivOfCardEq (α := Space r t w) (β := Fin n) (by
    simp only [Space,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    unfold t w
    omega)
  obtain ⟨D,hd,sc,mem⟩ := realize e (word w) inj closed
  refine ⟨D,hd,sc.trans ?_,?_⟩
  · rw [Nat.card_prod,vector_count,vector_count,Fintype.card_fin,Fintype.card_fin,← pow_add]
    rw [show r+t = k by unfold t; omega]
  intro C hc
  let proj : ↥(C ⊓ D) → Vec (Fin t) := fun g i => g.1.v (e (.inr (.inl i)))
  have recover (g : ↥(C ⊓ D)) :
      g.1 = changeIndex e (word w (origin (Fin r),proj g)) := by
    obtain ⟨x,hx⟩ := (mem g.1).mp g.2.2
    have hp : x.1 = origin _ := kernel e x (by rw [hx]; exact hc _ g.2.1)
    have hq : x.2 = proj g := by
      funext i
      unfold proj
      rw [← hx,index_vec]
      rfl
    exact hx.symm.trans (congrArg (fun z => changeIndex e (word w z)) (Prod.ext hp hq))
  have hi : Function.Injective proj := by
    intro g h he
    apply Subtype.ext
    rw [recover g,recover h,he]
  have ht := Nat.card_le_card_of_injective proj hi
  rw [vector_count,Fintype.card_fin] at ht
  exact ht

end Matching
end BinaryCube
