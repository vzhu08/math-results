import AstraLive.Defs

namespace Propelinear

variable {G X : Type*} [Group G] [MulAction G X]

/-- Each common orbit point is uniquely a chosen representative of its
relative group element translated by a common subgroup element. -/
theorem support_formula [Finite G] (o : X) (C D : Subgroup G)
    (hc : freeAt o C) (hd : freeAt o D) :
    (support o C ∩ support o D).ncard =
      Nat.card ↥(C ⊓ D) * (differences o C D).ncard := by
  have hex (g : ↥(differences o C D)) :
      ∃ a : G, a ∈ C ∧ a * (g : G) ∈ D := by
    obtain ⟨a, ha, b, hb, hab⟩ := g.property.2
    refine ⟨a, ha, ?_⟩
    rw [← hab, ← mul_assoc, mul_inv_cancel, one_mul]
    exact hb
  let rep (g : ↥(differences o C D)) : G := Classical.choose (hex g)
  have hrep (g : ↥(differences o C D)) :
      rep g ∈ C ∧ rep g * (g : G) ∈ D :=
    Classical.choose_spec (hex g)
  let P := ↥(C ⊓ D) × ↥(differences o C D)
  let A (p : P) : G := (p.1 : G) * rep p.2
  let B (p : P) : G := A p * (p.2 : G)
  have hA (p : P) : A p ∈ C :=
    C.mul_mem p.1.property.1 (hrep p.2).1
  have hB (p : P) : B p ∈ D := by
    change ((p.1 : G) * rep p.2) * (p.2 : G) ∈ D
    rw [mul_assoc]
    exact D.mul_mem p.1.property.2 (hrep p.2).2
  have hact (p : P) : B p • o = A p • o := by
    change (A p * (p.2 : G)) • o = A p • o
    rw [mul_smul, p.2.property.1]
  let f : P → ↥(support o C ∩ support o D) := fun p =>
    ⟨A p • o, ⟨A p, hA p, rfl⟩, ⟨B p, hB p, hact p⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      have hx : A p • o = A q • o := congrArg Subtype.val he
      have ha : A p = A q := hc _ (hA p) _ (hA q) hx
      have hb : B p = B q :=
        hd _ (hB p) _ (hB q) ((hact p).trans (hx.trans (hact q).symm))
      have hg : p.2 = q.2 := by
        apply Subtype.ext
        change A p * (p.2 : G) = A q * (q.2 : G) at hb
        rw [ha] at hb
        exact mul_left_cancel hb
      refine Prod.ext ?_ hg
      apply Subtype.ext
      change (p.1 : G) * rep p.2 = (q.1 : G) * rep q.2 at ha
      rw [hg] at ha
      exact mul_right_cancel ha
    · intro x
      obtain ⟨a, ha, hax⟩ := x.property.1
      obtain ⟨b, hb, hbx⟩ := x.property.2
      have hfix : (a⁻¹ * b) • o = o := by
        rw [mul_smul, hbx, ← hax, inv_smul_smul]
      let g : ↥(differences o C D) :=
        ⟨a⁻¹ * b, hfix, a, ha, b, hb, rfl⟩
      have ht : a * (rep g)⁻¹ ∈ C ⊓ D := by
        refine ⟨C.mul_mem ha (C.inv_mem (hrep g).1), ?_⟩
        have heq : a * (rep g)⁻¹ = b * (rep g * (g : G))⁻¹ := by
          change a * (rep g)⁻¹ = b * (rep g * (a⁻¹ * b))⁻¹
          group
        rw [heq]
        exact D.mul_mem hb (D.inv_mem (hrep g).2)
      refine ⟨(⟨a * (rep g)⁻¹, ht⟩, g), ?_⟩
      apply Subtype.ext
      change (a * (rep g)⁻¹ * rep g) • o = (x : X)
      rw [mul_assoc, inv_mul_cancel, mul_one]
      exact hax
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

end Propelinear
