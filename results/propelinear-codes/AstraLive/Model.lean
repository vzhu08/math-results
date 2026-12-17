import AstraLive.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.VecNotation

noncomputable section
open Propelinear
namespace BinaryCube

abbrev Vec (I : Type) := I → Bool
def origin (I : Type) : Vec I := fun _ => false

/-- The permutation records the input coordinate read by each output coordinate. -/
@[ext] structure Motion (I : Type) where
  v : Vec I
  p : Equiv.Perm I

variable {I : Type}

def mix (x : Vec I) (p : I → I) (y : Vec I) : Vec I := fun i => x i ^^ y (p i)

instance : Group (Motion I) where
  one := ⟨origin I,1⟩
  mul g h := ⟨mix g.v g.p h.v,g.p.trans h.p⟩
  inv g := ⟨g.v ∘ g.p.symm,g.p.symm⟩
  mul_assoc a b c := by
    apply Motion.ext
    · exact funext fun i => Bool.xor_assoc _ _ _
    rfl
  one_mul a := by
    apply Motion.ext
    · exact funext fun i => Bool.false_xor _
    rfl
  mul_one a := by
    apply Motion.ext
    · exact funext fun i => Bool.xor_false _
    rfl
  inv_mul_cancel a := by
    apply Motion.ext
    · exact funext fun i => Bool.xor_self _
    exact Equiv.Perm.ext fun i => a.p.apply_symm_apply i

instance : MulAction (Motion I) (Vec I) where
  smul g x := mix g.v g.p x
  one_smul x := funext fun i => Bool.false_xor (x i)
  mul_smul a b x := funext fun i => Bool.xor_assoc (a.v i) (b.v (a.p i)) (x (b.p (a.p i)))

instance [Finite I] : Finite (Motion I) :=
  Finite.of_injective (fun g : Motion I => (g.v,g.p))
    (fun _ _ e => Motion.ext (congrArg Prod.fst e) (congrArg Prod.snd e))

/-- Subspaces over the two-element field are precisely the subsets containing
zero and closed under coordinatewise exclusive or. -/
def LinearCode (n k d : ℕ) (F : Set (Set (Vec (Fin n)))) : Prop :=
  (∀ U ∈ F, origin (Fin n) ∈ U ∧ (∀ x ∈ U, ∀ y ∈ U, (fun i => x i ^^ y i) ∈ U) ∧
    U.ncard = 2 ^ k) ∧
  ∀ U ∈ F, ∀ V ∈ F, U ≠ V → (U ∩ V).ncard ≤ 2 ^ (k - (d+1)/2)

end BinaryCube
