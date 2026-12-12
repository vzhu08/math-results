module

public import Atoms.Cardinality
public import Mathlib.Computability.PartrecCode

@[expose] public section
namespace Atoms
open Cardinal

theorem countable_computable : {x : Bits | Computable x}.Countable := by
  let f : {x : Bits // Computable x} → {u : ℕ → ℕ // Computable u} :=
    fun x => ⟨fun i => Encodable.encode (x.val i), Computable.encode_iff.mpr x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    have g := congrArg Subtype.val h
    apply Subtype.ext
    funext i
    exact Encodable.encode_injective (congrFun g i)
  exact Set.countable_coe_iff.mp hf.countable

/-- Both parts of Open Problem 5, simultaneously. -/
theorem continuum_noncomputable_atoms :
    ∃ R : Set Bits, #R = 𝔠 ∧ (∀ x ∈ R, Atom x ∧ ¬ Computable x) ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y → ¬Maps x y := by
  let := countable_computable.to_subtype
  exact antichain {x : Bits | Computable x} (mk_le_aleph0.trans_lt aleph0_lt_continuum)

theorem noncomputable_atom : ∃ x : Bits, Atom x ∧ ¬ Computable x :=
  beyond_countable _ countable_computable

end Atoms
