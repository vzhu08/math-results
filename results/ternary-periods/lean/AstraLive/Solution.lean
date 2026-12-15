import AstraLive.Statement
import AstraLive.Packing
import AstraLive.Sharp

namespace Nussbaum

def bit (a : Fin 3) : Option Bool :=
  if a = 0 then some false else if a = 2 then some true else none

def Compatible (a b : Fin 3) : Prop :=
  ∀ p q, bit a = some p → bit b = some q → p = q

instance (a b : Fin 3) : Decidable (Compatible a b) := by
  unfold Compatible
  infer_instance

theorem cell_injective : ∀ a b, bit a = bit b → a = b := by decide

theorem cell_neg : ∀ a b : Fin 3, Compatible a b →
    Compatible ⟨2 - a.val, by omega⟩ ⟨2 - b.val, by omega⟩ := by decide

theorem cell_min : ∀ a b c d : Fin 3, Compatible a b → Compatible c d →
    Compatible (min a c) (min b d) := by decide

theorem cell_max : ∀ a b c d : Fin 3, Compatible a b → Compatible c d →
    Compatible (max a c) (max b d) := by decide

variable {n : ℕ}

def face (x : State n) : Face n := fun i => bit (x i)

theorem face_inj : Function.Injective (face (n := n)) :=
  fun _ _ eq => funext (fun i => cell_injective _ _ (congrFun eq i))

theorem preserves {x y : State n} (h : Meet (face x) (face y)) (f : Formula n) :
    Compatible (f.eval x) (f.eval y) := by
  induction f with
  | var i => exact h i
  | const v => exact fun _ _ ha hb => Option.some.inj (ha.symm.trans hb)
  | neg f ih => exact cell_neg _ _ ih
  | conj f g ih ik => exact cell_min _ _ _ _ ih ik
  | disj f g ih ik => exact cell_max _ _ _ _ ih ik

theorem circular {p : ℕ} [NeZero p] (F : ZMod p → Face n)
    (h : ∀ a b, Meet (F a) (F b) → Meet (F (a + 1)) (F (b + 1))) :
    Graph F {d | Meet (F 0) (F d)} := by
  have shift (a b t : ZMod p) (hab : Meet (F a) (F b)) :
      Meet (F (a + t)) (F (b + t)) := by
    have hn (k : ℕ) : Meet (F (a + k)) (F (b + k)) := by
      induction k with
      | zero => simpa
      | succ k ih => simpa only [Nat.cast_succ, ← add_assoc] using h _ _ ih
    simpa only [ZMod.natCast_zmod_val] using hn t.val
  intro a b
  change Meet _ _ ↔ Meet (F 0) (F (b - a))
  constructor
  · intro hab
    simpa [sub_eq_add_neg] using shift a b (-a) hab
  · intro hab
    simpa using shift 0 (b - a) a hab

theorem period_bound {n p : ℕ} [NeZero p] (f : Fin n → Formula n)
    (x : ZMod p → State n) (distinct : Function.Injective x)
    (step : ∀ t i, x (t + 1) i = (f i).eval (x t)) :
    p ≤ 2 ^ n := by
  have hg : Graph (fun a => face (x a)) {d | Meet (face (x 0)) (face (x d))} := by
    apply circular
    intro a b hab i
    change Compatible (x (a + 1) i) (x (b + 1) i)
    rw [step a i, step b i]
    exact preserves hab (f i)
  simpa only [ZMod.card] using cube_bound hg (face_inj.comp distinct)

theorem least_period_bound {n : ℕ} (f : Fin n → Formula n) (x : State n) :
    Function.minimalPeriod (transform f) x ≤ 2 ^ n := by
  let T := transform f
  let p := Function.minimalPeriod T x
  by_cases hp : p = 0
  · change p ≤ _
    rw [hp]
    exact Nat.zero_le _
  let : NeZero p := ⟨hp⟩
  let y (t : ZMod p) := T^[t.val] x
  have hi : Function.Injective y := by
    intro a b h
    apply ZMod.val_injective p
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := T) (x := x) a.val_lt b.val_lt).mp h
  apply period_bound f y hi
  intro t i
  have e : y (t + 1) = T (y t) := by
    have ht : t + 1 = ((t.val + 1 : ℕ) : ZMod p) := by simp
    unfold y
    rw [ht, ZMod.val_natCast]
    exact Function.iterate_mod_minimalPeriod_eq.trans (Function.iterate_succ_apply' _ _ _)
  exact congrFun e i

theorem face_packing {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (F : G → Fin n → Option Bool) (inj : Function.Injective F)
    (shift : ∀ a b t, (∀ i p q, F a i = some p → F b i = some q → p = q) →
      (∀ i p q, F (a + t) i = some p → F (b + t) i = some q → p = q))
    (V : Finset (Fin n → Bool))
    (cover : ∀ g x, (∀ i b, F g i = some b → x i = b) → x ∈ V) :
    Fintype.card G ≤ V.card := by
  have hg : Graph F {d | Meet (F 0) (F d)} := by
    intro a b
    change Meet _ _ ↔ Meet (F 0) (F (b - a))
    constructor
    · intro hab
      simpa [sub_eq_add_neg] using (show Meet (F (a + -a)) (F (b + -a)) from
        shift a b (-a) hab)
    · intro hab
      simpa using (show Meet (F (0 + a)) (F (b - a + a)) from shift 0 (b - a) a hab)
  exact packing hg inj cover

end Nussbaum
