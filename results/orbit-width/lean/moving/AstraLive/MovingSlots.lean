import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

theorem OrbitWidth.movingSlots
    (G X S T B : Type) [Group G] [Fintype G] [Fintype X]
    [Fintype S] [Fintype T] [Fintype B]
    [MulAction G X] [MulAction G S] [MulAction G T]
    (s : S) (t : T) (x : X) (J : Finset B)
    (trans : ∀ z : S, ∃ g : G, g • s = z)
    (freeS : ∀ (g : G) (y : X), g • s = s → g • y = y → g = 1)
    (freeT : ∀ g : G, g • t = t → g • x = x → g = 1)
    (card : J.card * Fintype.card S = Fintype.card G)
    (blocks : Fintype.card B = Fintype.card X) :
    (Function.Injective (fun g : G => (g • x, g • t))) ∧
    ∃ f : (↥J × X × S) ≃ (B × G),
      (∀ (a : ↥J) (y : X) (z : S),
        (f (a, y, z)).2 • s = z) ∧
      (∀ (g : G) (a : ↥J) (y : X) (z : S),
        f (a, g • y, g • z) = ((f (a, y, z)).1, g * (f (a, y, z)).2)) := by
  classical
  constructor
  · intro g h he
    obtain ⟨hx, ht⟩ := Prod.mk.inj he
    have e : h⁻¹ * g = 1 := freeT _ (by rw [mul_smul, ht, inv_smul_smul])
      (by rw [mul_smul, hx, inv_smul_smul])
    exact (inv_mul_eq_one.mp e).symm
  -- Keep the block coordinate separate from the orbits on X × S.
  let R : Setoid (X × S) :=
    { r := fun p q => ∃ g : G, g • p.1 = q.1 ∧ g • p.2 = q.2
      iseqv := by
        constructor
        · exact fun p => ⟨1, one_smul _ _, one_smul _ _⟩
        · rintro p q ⟨g, hy, hz⟩
          exact ⟨g⁻¹, by rw [← hy, inv_smul_smul], by rw [← hz, inv_smul_smul]⟩
        · rintro p q w ⟨g, hy, hz⟩ ⟨h, hy', hz'⟩
          exact ⟨h * g, by rw [mul_smul, hy, hy'], by rw [mul_smul, hz, hz']⟩ }
  let O := Quotient R
  let π := Quotient.mk R
  let : Fintype O := Fintype.ofSurjective π Quotient.mk_surjective
  -- Choose every representative at the common state s.
  have rep : ∀ o : O, ∃ y : X, π (y, s) = o := by
    intro o
    obtain ⟨⟨y, z⟩, rfl⟩ := Quotient.mk_surjective o
    obtain ⟨g, hg⟩ := trans z
    exact ⟨g⁻¹ • y, Quotient.sound ⟨g, smul_inv_smul _ _, hg⟩⟩
  choose u hu using rep
  let P : O × G → X × S := fun p => (p.2 • u p.1, p.2 • s)
  have hπ (o : O) (g : G) : π (P (o, g)) = o := by
    exact (Quotient.sound (s := R) (a := (u o, s)) (b := P (o, g))
      ⟨g, rfl, rfl⟩).symm.trans (hu o)
  have hP : Function.Bijective P := by
    constructor
    · rintro ⟨o, g⟩ ⟨q, h⟩ he
      have ho : o = q := (hπ o g).symm.trans ((congrArg π he).trans (hπ q h))
      subst q
      have hy : g • u o = h • u o := congrArg Prod.fst he
      have hz : g • s = h • s := congrArg Prod.snd he
      have e : h⁻¹ * g = 1 := freeS _ (u o) (by rw [mul_smul, hz, inv_smul_smul])
        (by rw [mul_smul, hy, inv_smul_smul])
      rw [inv_mul_eq_one.mp e]
    · rintro ⟨y, z⟩
      obtain ⟨g, hy, hz⟩ := Quotient.exact (hu (π (y, z)))
      exact ⟨(π (y, z), g), Prod.ext hy hz⟩
  let E := Equiv.ofBijective P hP
  -- The orbit coordinate together with the old block indexes B.
  have hcard : Fintype.card (↥J × O) = Fintype.card B := by
    apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := G))
    have he := Fintype.card_congr E
    rw [Fintype.card_prod, Fintype.card_prod] at he
    rw [Fintype.card_prod, Fintype.card_coe, Nat.mul_assoc, he, blocks, ← card]
    exact Nat.mul_left_comm _ _ _
  let e : (↥J × O) ≃ B := Fintype.equivOfCardEq hcard
  let f := (Equiv.prodCongr (Equiv.refl ↥J) E.symm).trans
    ((Equiv.prodAssoc ↥J O G).symm.trans (Equiv.prodCongr e (Equiv.refl G)))
  have hf (a : ↥J) (y : X) (z : S) :
      f (a, y, z) = (e (a, (E.symm (y, z)).1), (E.symm (y, z)).2) := rfl
  refine ⟨f, ?_, ?_⟩
  · intro a y z
    rw [hf]
    exact congrArg Prod.snd (E.apply_symm_apply (y, z))
  · intro g a y z
    have he : E.symm (g • y, g • z) = ((E.symm (y, z)).1, g * (E.symm (y, z)).2) := by
      apply E.injective
      rw [E.apply_symm_apply]
      let p := E.symm (y, z)
      have hy : p.2 • u p.1 = y := congrArg Prod.fst (E.apply_symm_apply (y, z))
      have hz : p.2 • s = z := congrArg Prod.snd (E.apply_symm_apply (y, z))
      change (g • y, g • z) = ((g * p.2) • u p.1, (g * p.2) • s)
      rw [mul_smul, mul_smul, hy, hz]
    rw [hf, hf, he]
