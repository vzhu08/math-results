import AstraLive.Survival
import AstraLive.Pairing
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Suppression at free ports and the marked partition function. -/

noncomputable section
open scoped Classical
open Fintype
namespace CircuitPorts

variable {A V : Type} {r : ℕ}

def Chain (e : Pairing A) (p : A → A) :=
  Quot (fun x y => e.mate x = y ∨ p x = y)

def link (e : Pairing A) (p : A → A) (x : A) : Chain e p := Quot.mk _ x

def expose (T : Finset V) (o : State {v // v ∉ T} r) (x : Port V r) : Port V r :=
  if h : x.1 ∈ T then x else (x.1, (o ⟨x.1,h⟩).mate x.2)

def embed (T : Finset V) (x : Port (↥T) r) : Port V r := (x.1.val, x.2)

def Induced (e : Pairing (Port V r)) (T : Finset V) (o : State {v // v ∉ T} r)
    (g : Pairing (Port (↥T) r)) : Prop :=
  ∀ x y, link e (expose T o) (embed T x) = link e (expose T o) (embed T y) ↔
    x = y ∨ g.mate x = y

def Closed (e : Pairing (Port V r)) (T : Finset V) (o : State {v // v ∉ T} r) :=
  {q : Chain e (expose T o) // ¬ ∃ x, link e (expose T o) (embed T x) = q}

instance [Finite A] (e p : Pairing A) : Finite (Circuit e p) :=
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

instance [Finite A] (e p : Pairing A) : Fintype (Circuit e p) := Fintype.ofFinite _

def visits (e : Pairing (Port V r)) (m : State V r)
    (c : Circuit e (localPairs m) → Bool) (v : V) : ℝ :=
  (∑ i : Slot r, if c (Quot.mk _ (v,i)) then (1 : ℝ) else 0) / 2

variable [Fintype V]

def Q (e : Pairing (Port V r)) (a : ℝ) : ℝ :=
  (∑ m : State V r, ∑ c : Circuit e (localPairs m) → Bool,
    Real.exp (-a * ∑ v, visits e m c v)) / card (State V r)

end CircuitPorts

namespace CircuitPorts

variable {A V : Type} {r : ℕ}

section Boundary

open Equiv.Perm
variable (e : Pairing A) (p : A → A) (hp : Function.Involutive p)
include hp

private theorem reflect_pow (x : A) (hx : p x = x)
    (f : Equiv.Perm A) (hf : ∀ z, f z = e.mate (p z))
    (n : ℕ) : (f ^ n) (p ((f ^ n) x)) = x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have q (z : A) : f (p (f z)) = p z := by rw [hf, hp, hf, e.inv]
    rw [pow_succ, Equiv.Perm.mul_apply, show (f ^ n * f) x = f ((f ^ n) x) by
      rw [← pow_succ, pow_succ', Equiv.Perm.mul_apply], q, ih]

/-- The free ends of an alternating chain are the fixed points of the
partial pairing on that component. -/
private theorem two_ends [Finite A] (x : A) (hx : p x = x)
    (f : Equiv.Perm A) (hf : ∀ z, f z = e.mate (p z)) :
    ∃! y, p y = y ∧ y ≠ x ∧ f.SameCycle x y := by
  have rev := reflect_pow e p hp x hx f hf
  obtain ⟨k,hk,_,he⟩ := (SameCycle.refl f x).exists_pow_eq''
  have hex : ∃ n : ℕ, 0 < n ∧ (f ^ n) x = x := ⟨k,hk,he⟩
  let m := Nat.find hex
  have hm : 0 < m ∧ (f ^ m) x = x := Nat.find_spec hex
  have least {n : ℕ} (hn : 0 < n) (h : (f ^ n) x = x) : m ≤ n :=
    Nat.find_min' hex ⟨hn,h⟩
  let i := m / 2
  have even : m = i + i := by
    by_contra h
    have hodd : m = i + 1 + i := by dsimp [i] at *; omega
    have eq : f ((f ^ i) x) = p ((f ^ i) x) := by
      apply (f ^ i).injective
      rw [rev, ← Equiv.Perm.mul_apply, ← pow_succ, ← Equiv.Perm.mul_apply, ← pow_add, ← hodd, hm.2]
    rw [hf] at eq
    exact e.free _ eq
  have hi : 0 < i ∧ i < m := by omega
  refine ⟨(f ^ i) x, ⟨?_, ?_, SameCycle.rfl.pow_right⟩, ?_⟩
  · apply (f ^ i).injective
    rw [rev, ← Equiv.Perm.mul_apply, ← pow_add, ← even, hm.2]
  · exact fun h => hi.2.not_ge (least hi.1 h)
  · rintro y ⟨hy, hne, hxy⟩
    have hy' : ∃ j : ℕ, (f ^ j) x = y := hxy.exists_nat_pow_eq
    let j := Nat.find hy'
    have hj : (f ^ j) x = y := Nat.find_spec hy'
    have hj0 : 0 < j := by
      by_contra! hj0
      rw [Nat.eq_zero_of_le_zero hj0, pow_zero, Equiv.Perm.one_apply] at hj
      exact hne hj.symm
    have hjm : j < m := by
      by_contra! h
      have eq : (f ^ (j - m)) x = y := by
        calc
          _ = (f ^ (j - m)) ((f ^ m) x) := by rw [hm.2]
          _ = y := by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h, hj]
      have : j ≤ j - m := Nat.find_min' hy' eq
      omega
    have dbl : (f ^ (j+j)) x = x := by
      rw [pow_add, Equiv.Perm.mul_apply, hj, ← hy, ← hj]
      exact rev j
    have h₁ := least (by omega : 0 < j+j) dbl
    have h₂ : j+j ≤ m := by
      by_contra! h
      have eq : (f ^ (j+j-m)) x = x := by
        calc
          _ = (f ^ (j+j-m)) ((f ^ m) x) := by rw [hm.2]
          _ = x := by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel h₁, dbl]
      have := least (by omega : 0 < j+j-m) eq
      omega
    rw [show i = j by omega, hj]

end Boundary

section Chains

open Equiv.Perm
variable (e : Pairing A) (p : A → A)

theorem link_e (x : A) : link e p x = link e p (e.mate x) := Quot.sound (Or.inl rfl)
theorem link_p (x : A) : link e p x = link e p (p x) := Quot.sound (Or.inr rfl)

private theorem unique_end [Finite A] (hp : Function.Involutive p) (x : A) (hx : p x = x) :
    ∃! y, p y = y ∧ y ≠ x ∧ link e p x = link e p y := by
  let f : Equiv.Perm A :=
    ⟨e.mate ∘ p, p ∘ e.mate, fun z => by simp [e.inv _, hp _],
      fun z => by simp [e.inv _, hp _]⟩
  have hf : ∀ z, f z = e.mate (p z) := fun _ => rfl
  have stable (z : A) (hz : f.SameCycle x z) : f.SameCycle x (p z) := by
    obtain ⟨i,rfl⟩ := hz.exists_nat_pow_eq
    exact (Eq.sameCycle (reflect_pow e p hp x hx f hf i) f).of_pow_left.symm
  have same (z : A) : f.SameCycle x z ↔ f.SameCycle x (p z) :=
    ⟨stable z, fun h => hp z ▸ stable (p z) h⟩
  let pred : Chain e p → Prop := Quot.lift (f.SameCycle x) (by
    rintro z _ (rfl|rfl)
    · apply propext
      simpa only [hf, hp z] using
        (same z).trans (sameCycle_apply_right (f := f) (x := x) (y := p z)).symm
    · exact propext (same z))
  have iff (z : A) : link e p x = link e p z ↔ f.SameCycle x z := by
    constructor
    · intro h
      change pred (link e p z)
      rw [← h]
      exact SameCycle.rfl
    · intro h
      obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hf]
        exact ih.trans ((link_p e p _).trans (link_e e p _))
  simp_rw [iff]
  exact two_ends e p hp x hx f hf

end Chains

section Induce

variable (e : Pairing (Port V r)) (T : Finset V) (o : State {v // v ∉ T} r)

private theorem expose_inv : Function.Involutive (expose T o) := by
  rintro ⟨v,i⟩
  by_cases h : v ∈ T
  · simp [expose, h]
  · simp [expose, h, (o ⟨v,h⟩).inv i]

private theorem expose_fixed (x : Port V r) :
    expose T o x = x ↔ x.1 ∈ T := by
  obtain ⟨v,i⟩ := x
  by_cases h : v ∈ T
  · simp [expose,h]
  · simp [expose,h, (o ⟨v,h⟩).free i]

private theorem embed_inj : Function.Injective (embed (r := r) T) := by
  rintro ⟨⟨v,hv⟩,i⟩ ⟨⟨w,hw⟩,j⟩
  simp [embed]

variable [Fintype V]

private theorem construct : ∃ g, Induced e T o g := by
  let L := fun x => link e (expose T o) (embed T x)
  have ends (x : Port (↥T) r) : ∃! y, y ≠ x ∧ L x = L y := by
    have h := unique_end e _ (expose_inv T o) (embed T x)
      ((expose_fixed T o _).mpr x.1.property)
    obtain ⟨⟨v,i⟩,⟨hv,hn,hl⟩,hu⟩ := h
    let y : Port (↥T) r := (⟨v,(expose_fixed T o _).mp hv⟩,i)
    refine ⟨y, ⟨fun eq => hn (congrArg (embed T) eq),hl⟩, ?_⟩
    rintro z ⟨hz,he⟩
    exact embed_inj T (hu (embed T z) ⟨(expose_fixed T o _).mpr z.1.property,
      fun eq => hz (embed_inj T eq),he⟩)
  choose g hg using fun x => (ends x).exists
  have inv : Function.Involutive g := fun x =>
    (ends (g x)).unique (hg _) ⟨(hg x).1.symm,(hg x).2.symm⟩
  refine ⟨⟨g,inv,fun x => (hg x).1⟩,fun x y => ?_⟩
  constructor
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ((ends x).unique (hg x) ⟨Ne.symm hxy,h⟩)
  · rintro (rfl|rfl)
    · rfl
    · exact (hg x).2

end Induce
section ZeroField

variable [Fintype V]

theorem zero_moment (e : Pairing (Port V r)) :
    Q e 0 = (∑ m : State V r, (2 : ℝ) ^ Nat.card (Circuit e (localPairs m))) /
      (card (State V r) : ℝ) := by
  unfold Q
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Nat.card_eq_fintype_card]

omit [Fintype V] in
theorem visits_bounds (e : Pairing (Port V r)) (m : State V r)
    (c : Circuit e (localPairs m) → Bool) (v : V) :
    0 ≤ visits e m c v ∧ visits e m c v ≤ r := by
  unfold visits
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (by norm_num)
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun i _ => ?_)).trans ?_
    · split <;> norm_num
    · simp [Slot, mul_comm]

end ZeroField

variable [Fintype V]

theorem exists_induced (e : Pairing (Port V r)) (T : Finset V)
    (o : State {v // v ∉ T} r) : ∃ g, Induced e T o g := construct e T o

theorem orientation_Q (e : Pairing (Port V r)) :
    (Nat.card {c // Eulerian e c} : ℝ) /
        (((Nat.choose (2 * r) r : ℝ) / 2 ^ r) ^ card V) = Q e 0 := by
  rw [zero_moment,orientation_moment]

end CircuitPorts

/- Source continuation of Chains.lean, assembled by replay.py --packing. -/
/-! Expand over marked edge sets and retain all degree-zero-or-two subsets. -/

noncomputable section
open scoped Classical
open Fintype

namespace CircuitPorts

variable {V : Type} {r : ℕ}

/-- Which local pairings preserve a given port color? -/
def Preserves (c : Slot r → Bool) (p : Pairing (Slot r)) : Prop :=
  ∀ i, c (p.mate i) = c i

def EdgeColor (e : Pairing (Port V r)) (c : Port V r → Bool) : Prop :=
  ∀ x, c (e.mate x) = c x

def SimpleAt (d : Slot r → Bool) : Prop :=
  (∀ i, d i = false) ∨ ∃ i j, i ≠ j ∧ ∀ l, d l = true ↔ l = i ∨ l = j

def Packing (e : Pairing (Port V r)) (c : Port V r → Bool) : Prop :=
  EdgeColor e c ∧ ∀ v, SimpleAt (fun i => c (v,i))

def siteWeight (d : Slot r → Bool) : ℝ :=
  if ∀ i, d i = false then 1 else 1 / ((2 : ℝ) * r - 1)

variable [Fintype V]

def penalty (a : ℝ) (c : Port V r → Bool) : ℝ :=
  Real.exp (-a * ∑ v, (∑ i : Slot r, if c (v,i) then (1 : ℝ) else 0) / 2)

def localProb (d : Slot r → Bool) : ℝ :=
  (card {p // Preserves d p} : ℝ) / card (Pairing (Slot r))

private def renamePairs (σ : Equiv.Perm (Slot r)) (p : Pairing (Slot r)) :
    Pairing (Slot r) where
  mate x := σ (p.mate (σ.symm x))
  inv x := by simp [p.inv _]
  free x h := p.free (σ.symm x) (σ.injective (h.trans (σ.apply_symm_apply x).symm))

private theorem same_size (i j k : Slot r) (hij : i ≠ j) (hik : i ≠ k) :
    card {p : Pairing (Slot r) // p.mate i = k} =
      card {p : Pairing (Slot r) // p.mate i = j} := by
  let σ := Equiv.swap j k
  have hfix : σ.symm i = i := by simp [σ,Equiv.swap_apply_of_ne_of_ne hij hik]
  have inj : Function.Injective (Pairing.mate (A := Slot r)) := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl
  have inv : Function.Involutive (renamePairs σ) := by
    intro p
    apply inj
    funext x
    simp [renamePairs,σ]
  let F : Equiv.Perm (Pairing (Slot r)) := ⟨_,_,inv,inv⟩
  apply card_congr
  refine F.subtypeEquiv ?_
  intro p
  change p.mate i = k ↔ σ (p.mate (σ.symm i)) = j
  rw [hfix,← σ.eq_symm_apply]
  simp [σ]

private theorem count_positive (r : ℕ) : 0 < card (Pairing (Slot r)) := by
  have aux : 0 < card (Pairing (Slot r)) * 2 ^ r := by
    rw [pairing_count]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
  exact Nat.pos_of_mul_pos_right aux

theorem uniform_mate (i j : Slot r) (hij : i ≠ j) :
    (card {p : Pairing (Slot r) // p.mate i = j} : ℝ) / card (Pairing (Slot r)) =
      1 / ((2 : ℝ) * r - 1) := by
  have count : card (Pairing (Slot r)) =
      (2*r - 1) * card {p : Pairing (Slot r) // p.mate i = j} := by
    calc
      _ = ∑ p : Pairing (Slot r), ∑ k ∈ Finset.univ.erase i,
          if p.mate i = k then 1 else 0 := by
        simp [Pairing.free]
      _ = ∑ _k ∈ Finset.univ.erase i,
          card {p : Pairing (Slot r) // p.mate i = j} := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← same_size i j k hij (Ne.symm (Finset.mem_erase.mp hk).1),
          card_subtype,Finset.sum_boole,Nat.cast_id]
      _ = _ := by simp [Slot,Finset.card_erase_of_mem]
  have hpos := count_positive r
  have hdeg : 1 ≤ 2*r := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hq : 0 < 2*r - 1 := Nat.pos_of_mul_pos_right (count ▸ hpos)
  have hreal := congrArg Nat.cast (α := ℕ) (β := ℝ) count
  rw [Nat.cast_mul, Nat.cast_sub hdeg] at hreal
  push_cast at hreal
  have hq' : (0 : ℝ) < 2*r - 1 := by
    have hlt : (1 : ℝ) < 2*r := by exact_mod_cast (show 1 < 2*r by omega)
    linarith
  rw [div_eq_div_iff (Nat.cast_pos.mpr hpos).ne' hq'.ne',one_mul,mul_comm]
  exact hreal.symm

private def Compatible (c : Port V r → Bool) (m : State V r) : Prop :=
  ∀ v, Preserves (fun i => c (v,i)) (m v)

private def colorEquiv (e : Pairing (Port V r)) (m : State V r) :
    (Circuit e (localPairs m) → Bool) ≃ {c : {c // EdgeColor e c} // Compatible c.val m} where
  toFun c := ⟨⟨fun x => c (Quot.mk _ x), fun x =>
    congrArg c (Eq.symm (Quot.sound (Or.inl rfl)))⟩,fun v i =>
      congrArg c (Eq.symm (Quot.sound (Or.inr rfl)))⟩
  invFun d := Quot.lift d.val.val (by
    rintro x _ (rfl|rfl)
    · exact (d.val.property x).symm
    · exact (d.property x.1 x.2).symm)
  left_inv c := by
    funext q
    induction q using Quot.inductionOn with
    | h x => rfl
  right_inv _ := rfl

private theorem compatible_card (c : Port V r → Bool) :
    card {m // Compatible c m} =
      ∏ v, card {p // Preserves (fun i => c (v,i)) p} := by
  rw [← Fintype.card_pi]
  refine card_congr ⟨fun m v => ⟨m.val v,m.property v⟩,
    fun g => ⟨fun v => (g v).val,fun v => (g v).property⟩, ?_, ?_⟩ <;> intro <;> rfl

private theorem color_sum (e : Pairing (Port V r)) (m : State V r) (a : ℝ) :
    (∑ c : Circuit e (localPairs m) → Bool,
      Real.exp (-a * ∑ v, visits e m c v)) =
    ∑ c : {c // EdgeColor e c}, if Compatible c.val m then penalty a c.val else 0 := by
  rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun c : {c // EdgeColor e c} =>
    Compatible c.val m) (by simp)]
  exact Fintype.sum_equiv (colorEquiv e m) _ _ fun c => rfl

theorem edge_expansion (e : Pairing (Port V r)) (a : ℝ) :
    Q e a = ∑ c : {c // EdgeColor e c}, penalty a c.val *
      ∏ v, localProb (fun i => c.val (v,i)) := by
  unfold Q
  simp_rw [fun m => color_sum e m a]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    compatible_card, Fintype.card_fun]
  simp only [localProb, Finset.prod_mul_distrib, Nat.cast_prod, Nat.cast_pow,
    Finset.prod_const, Finset.card_univ, div_eq_mul_inv]
  ring

private theorem local_simple (d : Slot r → Bool) (h : SimpleAt d) :
    localProb d = siteWeight d := by
  unfold localProb siteWeight
  split
  · next hd =>
    have hall : ∀ p : Pairing (Slot r), Preserves d p := fun p i => by rw [hd,hd]
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun p _ => hall p),
      Finset.card_univ, div_self]
    exact (Nat.cast_pos.mpr (count_positive r)).ne'
  · next hd =>
    obtain ⟨i,j,hij,hc⟩ := h.resolve_left hd
    have equiv (p : Pairing (Slot r)) : Preserves d p ↔ p.mate i = j := by
      constructor
      · intro hp
        have htrue : d (p.mate i) = true := (hp i).trans ((hc i).mpr (Or.inl rfl))
        exact ((hc _).mp htrue).resolve_left (p.free i)
      · intro hp l
        have hq : p.mate j = i := by rw [← hp,p.inv]
        apply Bool.eq_iff_iff.mpr
        rw [hc,hc]
        have aux (x : Slot r) : p.mate l = x ↔ l = p.mate x :=
          ⟨fun eq => by rw [← eq,p.inv],fun eq => by rw [eq,p.inv]⟩
        rw [aux,aux,hp,hq,or_comm]
    rw [card_congr ((Equiv.refl _).subtypeEquiv (q := fun p : Pairing (Slot r) => p.mate i = j) equiv)]
    exact uniform_mate i j hij

theorem packing_le_Q (e : Pairing (Port V r)) (a : ℝ) :
    (∑ c : {c // Packing e c}, penalty a c.val *
      ∏ v, siteWeight (fun i => c.val (v,i))) ≤ Q e a := by
  rw [edge_expansion]
  let incl : {c // Packing e c} ↪ {c // EdgeColor e c} :=
    ⟨fun c => ⟨c.val,c.property.1⟩,fun x y h => Subtype.ext (congrArg (fun u : {c // EdgeColor e c} => u.val) h)⟩
  let w := fun c : {c // EdgeColor e c} => penalty a c.val *
      ∏ v, localProb (fun i => c.val (v,i))
  refine le_trans (b := ∑ c ∈ Finset.univ.map incl, w c) ?_ ?_
  · rw [Finset.sum_map]
    apply le_of_eq
    refine Finset.sum_congr rfl fun c _ => ?_
    exact congrArg (fun x => penalty a c.val * x)
      (Finset.prod_congr rfl fun v _ => (local_simple _ (c.property.2 v)).symm)
  · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro c _ _
    exact mul_nonneg (Real.exp_pos _).le
      (Finset.prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem orientation_packing (e : Pairing (Port V r)) :
    (∑ c : {c // Packing e c}, ∏ v, siteWeight (fun i => c.val (v,i))) ≤
      (Nat.card {c // Eulerian e c} : ℝ) /
        (((Nat.choose (2 * r) r : ℝ) / 2 ^ r) ^ card V) := by
  rw [orientation_Q]
  simpa [penalty] using packing_le_Q e 0

end CircuitPorts

/- Source continuation of Chains.lean, assembled by replay.py --caps. -/

/-! Circuit-level projection preserves individual length and count caps. -/

noncomputable section
open scoped Classical
open Fintype

namespace CircuitPorts

variable {V : Type} {r : ℕ}

def atom (e : Pairing (Port V r)) (m : State V r)
    (C : Circuit e (localPairs m)) (v : V) : ℝ :=
  visits e m (fun D => decide (D = C)) v

def Hits (e : Pairing (Port V r)) (m : State V r) (T : Finset V)
    (C : Circuit e (localPairs m)) : Prop :=
  ∃ x : Port (↥T) r, (Quot.mk _ (embed T x) : Circuit e (localPairs m)) = C

/-- Outside the retained set all marking choices are free. -/
def TraceOK (e : Pairing (Port V r)) (m : State V r) (T : Finset V)
    (M L : ℕ) (c : Circuit e (localPairs m) → Bool) : Prop :=
  (∀ v : ↥T, visits e m c v.val ≤ 1) ∧
  Nat.card {C // c C = true ∧ Hits e m T C} ≤ M ∧
  ∀ C, c C = true → Hits e m T C → (∑ v : ↥T, atom e m C v.val) ≤ L

def Capped [Fintype V] (e : Pairing (Port V r)) (m : State V r)
    (M L : ℕ) (c : Circuit e (localPairs m) → Bool) : Prop :=
  (∀ v, visits e m c v ≤ 1) ∧ Nat.card {C // c C = true} ≤ M ∧
  ∀ C, c C = true → (∑ v, atom e m C v) ≤ L

theorem components [Fintype V] (e : Pairing (Port V r)) (m : State V r) (T : Finset V)
    (g : Pairing (Port (↥T) r)) (hg : Induced e T (fun v => m v.val) g) :
    ∃ F : (Closed e T (fun v => m v.val) ⊕ Circuit g (localPairs (fun v => m v.val))) ≃
        Circuit e (localPairs m),
      ∀ x : Port (↥T) r, F (Sum.inr (Quot.mk _ x)) = Quot.mk _ (embed T x) := by
  let o : State {v // v ∉ T} r := fun v => m v.val
  let i : State (↥T) r := fun v => m v.val
  let p := expose T o
  let L := link e p
  let endChain : Port (↥T) r → Chain e p := fun x => L (embed T x)
  let full : Port V r → Circuit e (localPairs m) := fun x => Quot.mk _ x
  let small : Port (↥T) r → Circuit g (localPairs i) := fun x => Quot.mk _ x
  have hout (x : Port V r) (hx : x.1 ∉ T) :
      p x = (localPairs m).mate x := by
    simp only [p, expose, dite_eq_right hx, o, localPairs]
  -- Each exposed chain belongs to a single full circuit.
  let merge : Chain e p → Circuit e (localPairs m) := by
    refine Quot.lift full ?_
    intro x y h
    rcases h with he | hp
    · exact Quot.sound (Or.inl he)
    · subst y
      by_cases hx : x.1 ∈ T
      · simp only [p, expose, dite_eq_left hx]
      · rw [hout x hx]
        exact Quot.sound (Or.inr rfl)
  let retain : Circuit g (localPairs i) → Circuit e (localPairs m) := by
    refine Quot.lift (fun x : Port (↥T) r => full (embed T x)) ?_
    intro x y h
    rcases h with he | hi
    · have hxy : endChain x = endChain y := (hg x y).mpr (Or.inr he)
      exact congrArg merge hxy
    · subst y
      exact Quot.sound (Or.inr rfl)
  let assemble : (Closed e T o ⊕ Circuit g (localPairs i)) →
      Circuit e (localPairs m) :=
    Sum.elim (fun q : Closed e T o => merge q.1) retain
  -- A chain with a retained endpoint determines its projected circuit.
  let decode : Chain e p → (Closed e T o ⊕ Circuit g (localPairs i)) :=
    fun q =>
      if h : ∃ x, endChain x = q then Sum.inr (small h.choose)
      else Sum.inl ⟨q, h⟩
  have onEnd (x : Port (↥T) r) :
      decode (endChain x) = Sum.inr (small x) := by
    have h : ∃ y, endChain y = endChain x := ⟨x, rfl⟩
    unfold decode
    rw [dite_eq_left h]
    have hs : small h.choose = small x := by
      rcases (hg h.choose x).mp h.choose_spec with hxy | hxy
      · exact congrArg small hxy
      · exact Quot.sound (Or.inl hxy)
    exact congrArg Sum.inr hs
  have onClosed (q : Closed e T o) : decode q.1 = Sum.inl q := by
    have h : ¬ ∃ x, endChain x = q.1 := q.2
    unfold decode
    rw [dite_eq_right h]
    rfl
  -- Decoding respects both kinds of full circuit edges.
  let project : Circuit e (localPairs m) →
      (Closed e T o ⊕ Circuit g (localPairs i)) := by
    refine Quot.lift (fun x => decode (L x)) ?_
    intro x y h
    rcases h with he | hm
    · have hxy : L x = L y := Quot.sound (Or.inl he)
      exact congrArg decode hxy
    · subst y
      by_cases hx : x.1 ∈ T
      · let a : Port (↥T) r := (⟨x.1, hx⟩, x.2)
        change decode (endChain a) = decode (endChain ((localPairs i).mate a))
        rw [onEnd, onEnd]
        have hs : small a = small ((localPairs i).mate a) :=
          Quot.sound (Or.inr rfl)
        exact congrArg Sum.inr hs
      · have hxy : L x = L ((localPairs m).mate x) :=
          Quot.sound (Or.inr (hout x hx))
        exact congrArg decode hxy
  have recover (q : Chain e p) : project (merge q) = decode q := by
    refine Quot.inductionOn q ?_
    intro x
    rfl
  have reassemble (q : Chain e p) : assemble (decode q) = merge q := by
    unfold decode
    split
    · rename_i h
      exact congrArg merge h.choose_spec
    · rfl
  refine ⟨⟨assemble, project, ?_, ?_⟩, ?_⟩
  · intro z
    rcases z with q | c
    · exact (recover q.1).trans (onClosed q)
    · refine Quot.inductionOn c ?_
      intro x
      exact onEnd x
  · intro c
    refine Quot.inductionOn c ?_
    intro x
    exact reassemble (L x)
  · intro x
    rfl

variable [Fintype V]

theorem cap_projection (e : Pairing (Port V r)) (m : State V r) (T : Finset V)
    (g : Pairing (Port (↥T) r)) (hg : Induced e T (fun v => m v.val) g) (M L : ℕ) :
    Nat.card {c // TraceOK e m T M L c} =
      2 ^ Nat.card (Closed e T (fun v => m v.val)) *
        Nat.card {c // Capped g (fun v => m v.val) M L c} := by
  obtain ⟨F,hF⟩ := components e m T g hg
  let i : State (↥T) r := fun v => m v.val
  let A := Closed e T (fun v => m v.val)
  let : Finite (Chain e (expose T (fun v => m v.val))) :=
    Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  let : Finite A := by unfold A Closed; infer_instance
  let B := Circuit g (localPairs i)
  let R : B → Circuit e (localPairs m) := fun z => F (.inr z)
  have hinj : Function.Injective R := fun _ _ h => Sum.inr.inj (F.injective h)
  have port (v : ↥T) (j : Slot r) :
      R (Quot.mk _ (v,j)) = Quot.mk _ (v.val,j) := hF (v,j)
  have hits (z : B) : Hits e m T (R z) := by
    obtain ⟨x,rfl⟩ := Quot.mk_surjective z
    exact ⟨x,(hF x).symm⟩
  have cover (z) (hz : Hits e m T z) : ∃ y, R y = z := by
    obtain ⟨x,rfl⟩ := hz
    exact ⟨Quot.mk _ x,hF x⟩
  have atom_eq (z : B) (v : ↥T) : atom e m (R z) v.val = atom g i z v := by
    unfold atom visits
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← port v j]
    simp
    split <;> rename_i he
    · rw [ite_eq_left (hinj he)]
    · rw [ite_eq_right (fun h => he (congrArg R h))]
  let splitBits := (F.symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow A B Bool)
  have valid (c : Circuit e (localPairs m) → Bool) :
      TraceOK e m T M L c ↔ Capped g i M L (splitBits c).2 := by
    let d := fun y => c (R y)
    change TraceOK e m T M L c ↔ Capped g i M L d
    have hv (v : ↥T) : visits e m c v.val = visits g i d v := by
      unfold visits
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← port v j]
    let send : {y // d y = true} → {z // c z = true ∧ Hits e m T z} :=
      fun y => ⟨R y, y.property, hits _⟩
    have hs : Function.Bijective send := by
      constructor
      · intro y z h
        exact Subtype.ext (hinj (congrArg (fun x => x.val) h))
      · rintro ⟨z,hz,hT⟩
        obtain ⟨y,rfl⟩ := cover z hT
        exact ⟨⟨y,hz⟩,rfl⟩
    unfold TraceOK Capped
    simp_rw [hv, ← Nat.card_congr (Equiv.ofBijective send hs)]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h y hy
      simpa only [atom_eq] using h (R y) hy (hits y)
    · intro h z hz hT
      obtain ⟨y,rfl⟩ := cover z hT
      simpa only [atom_eq] using h y hz
  let P : (A → Bool) × (B → Bool) → Prop := fun u => Capped g i M L u.2
  let uncurry : Subtype P ≃ (A → Bool) × {d // Capped g i M L d} :=
    ⟨fun u => (u.val.1,⟨u.val.2,u.property⟩),fun u => ⟨(u.1,u.2.val),u.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr ((splitBits.subtypeEquiv (q := P) valid).trans uncurry),
    Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), card_bool]

def packMean (e : Pairing (Port V r)) (M L : ℕ) : ℝ :=
  (∑ m : State V r, (Nat.card {c // Capped e m M L c} : ℝ)) / card (State V r)

theorem cap_average (e : Pairing (Port V r)) (T : Finset V)
    (G : State {v // v ∉ T} r → Pairing (Port (↥T) r))
    (hG : ∀ o, Induced e T o (G o)) (M L : ℕ) :
    (∑ o : State {v // v ∉ T} r, (2 : ℝ) ^ Nat.card (Closed e T o) * packMean (G o) M L) /
      card (State {v // v ∉ T} r) =
    (∑ m : State V r, (Nat.card {c // TraceOK e m T M L c} : ℝ)) / card (State V r) := by
  let splitV : State V r ≃ State {v // v ∉ T} r × State (↥T) r :=
    (Equiv.piEquivPiSubtypeProd (fun v => v ∈ T) (fun _ => Pairing (Slot r))).trans
      (Equiv.prodComm _ _)
  let w := fun u : State {v // v ∉ T} r × State (↥T) r =>
    (2 : ℝ) ^ Nat.card (Closed e T u.1) * Nat.card {c // Capped (G u.1) u.2 M L c}
  have hw : (∑ m : State V r, (Nat.card {c // TraceOK e m T M L c} : ℝ)) = ∑ u, w u := by
    refine Fintype.sum_equiv splitV _ w fun m => ?_
    rw [cap_projection e m T _ (hG _) M L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rfl
  rw [hw, Fintype.sum_prod_type, card_congr splitV, card_prod, Nat.cast_mul]
  simp only [packMean, w, div_eq_mul_inv, mul_inv_rev, ← Finset.mul_sum,
    ← Finset.sum_mul, ← mul_assoc]
  congr! 8

end CircuitPorts

/- Continuation of Chains, Packing and Caps. -/

noncomputable section
open scoped Classical
open Fintype
namespace CircuitPorts

variable {V : Type} {r : ℕ} [Fintype V]

/-- Nonempty, inclusion-minimal sets of edges of local degree zero or two. -/
def Single (e : Pairing (Port V r)) (d : Port V r → Bool) : Prop :=
  Packing e d ∧ (∃ x, d x = true) ∧
    ∀ f, Packing e f → f ≤ d → (∃ x, f x = true) → f = d

def pieces (e : Pairing (Port V r)) (c : Port V r → Bool) :=
  Finset.univ.filter fun d => Single e d ∧ d ≤ c

def verts (c : Port V r → Bool) : Finset V :=
  Finset.univ.filter fun v => ∃ i, c (v,i) = true

def EdgeCaps (e : Pairing (Port V r)) (M L : ℕ) (c : Port V r → Bool) : Prop :=
  Packing e c ∧ (pieces e c).card ≤ M ∧ ∀ d ∈ pieces e c, (verts d).card ≤ L

def paint (e : Pairing (Port V r)) (m : State V r)
    (b : Circuit e (localPairs m) → Bool) (x : Port V r) : Bool :=
  b (Quot.mk _ x)

def stripe (e : Pairing (Port V r)) (m : State V r)
    (C : Circuit e (localPairs m)) (x : Port V r) : Bool :=
  decide ((Quot.mk _ x : Circuit e (localPairs m)) = C)

omit [Fintype V] in
theorem simple_count (d : Slot r → Bool) :
    SimpleAt d ↔ (Finset.univ.filter fun i => d i = true).card = 0 ∨
      (Finset.univ.filter fun i => d i = true).card = 2 := by
  rw [Finset.card_eq_zero, Finset.card_eq_two]
  unfold SimpleAt
  apply or_congr
  · simp [Finset.ext_iff]
  · simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]

omit [Fintype V] in
theorem paint_preserves (e : Pairing (Port V r)) (m : State V r)
    (b : Circuit e (localPairs m) → Bool) :
    EdgeColor e (paint e m b) ∧ Compatible (paint e m b) m :=
  ⟨fun _ => congrArg b (Eq.symm (Quot.sound (Or.inl rfl))),
    fun _ _ => congrArg b (Eq.symm (Quot.sound (Or.inr rfl)))⟩

omit [Fintype V] in
theorem paint_simple (e : Pairing (Port V r)) (m : State V r)
    (b : Circuit e (localPairs m) → Bool) :
    (∀ v, visits e m b v ≤ 1) ↔ Packing e (paint e m b) := by
  have hp := paint_preserves e m b
  rw [Packing, and_iff_right hp.1]
  refine forall_congr' fun v => ?_
  let s := Finset.univ.filter (fun i => paint e m b (v,i) = true)
  have hv : visits e m b v = (s.card : ℝ) / 2 := by
    rw [visits, Finset.sum_boole]
    rfl
  rw [hv, simple_count]
  change (s.card : ℝ) / 2 ≤ 1 ↔ s.card = 0 ∨ s.card = 2
  have hn : s.card ≠ 1 := by
    intro h
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have hh : (m v).mate i ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hp.2 v i).trans (Finset.mem_filter.mp hi).2⟩
    exact (m v).free i (Finset.card_le_one_iff.mp h.le hh hi)
  constructor
  · intro h
    have hs : s.card ≤ 2 := by
      exact_mod_cast (show (s.card : ℝ) ≤ 2 by linarith)
    omega
  · rintro (h|h) <;> rw [h] <;> norm_num

theorem visit_verts (e : Pairing (Port V r)) (m : State V r)
    (b : Circuit e (localPairs m) → Bool) (hp : Packing e (paint e m b))
    (v : V) : visits e m b v = if v ∈ verts (paint e m b) then 1 else 0 := by
  let s := Finset.univ.filter (fun i => paint e m b (v,i) = true)
  have hv : v ∈ verts (paint e m b) ↔ 0 < s.card := by
    simp [verts, Finset.card_pos, Finset.Nonempty, s]
  have hc : s.card = 0 ∨ s.card = 2 := (simple_count _).mp (hp.2 v)
  simp only [hv, visits, Finset.sum_boole]
  change (s.card : ℝ) / 2 = if 0 < s.card then 1 else 0
  rcases hc with h|h <;> rw [h] <;> norm_num

private theorem piece_two_slots {c : Slot r → Bool} (hc : SimpleAt c)
    (i j : Slot r) (hne : i ≠ j) (hi : c i = true) (hj : c j = true)
    (k : Slot r) (hk : c k = true) : k = i ∨ k = j := by
  rcases hc with h0 | ⟨x, y, _, hxy⟩
  · rw [h0 i] at hi
    cases hi
  · rcases (hxy i).mp hi with hix | hiy
    · rcases (hxy j).mp hj with hjx | hjy
      · exact (hne (hix.trans hjx.symm)).elim
      · rw [hix, hjy]
        exact (hxy k).mp hk
    · rcases (hxy j).mp hj with hjx | hjy
      · rw [hiy, hjx]
        exact or_comm.mp ((hxy k).mp hk)
      · exact (hne (hiy.trans hjy.symm)).elim

private theorem piece_simple_iff_preserves {c d : Slot r → Bool}
    (p : Pairing (Slot r)) (hc : SimpleAt c) (hp : Preserves c p)
    (hle : ∀ i, d i ≤ c i) : SimpleAt d ↔ Preserves d p := by
  constructor
  · intro hd
    rcases hd with hz | ⟨i, j, hij, hs⟩
    · intro k
      exact (hz (p.mate k)).trans (hz k).symm
    · have hi : c i = true :=
        Bool.le_iff_imp.mp (hle i) ((hs i).mpr (Or.inl rfl))
      have hj : c j = true :=
        Bool.le_iff_imp.mp (hle j) ((hs j).mpr (Or.inr rfl))
      have heq (k : Slot r) : d k = c k := by
        refine le_antisymm (hle k) (Bool.le_iff_imp.mpr ?_)
        intro hk
        exact (hs k).mpr (piece_two_slots hc i j hij hi hj k hk)
      intro k
      exact (heq (p.mate k)).trans ((hp k).trans (heq k).symm)
  · intro hd
    by_cases h : ∃ i, d i = true
    · obtain ⟨i, hi⟩ := h
      have hj : d (p.mate i) = true := (hd i).trans hi
      have hij : i ≠ p.mate i := Ne.symm (p.free i)
      right
      refine ⟨i, p.mate i, hij, ?_⟩
      intro k
      constructor
      · intro hk
        exact piece_two_slots hc i (p.mate i) hij
          (Bool.le_iff_imp.mp (hle i) hi)
          (Bool.le_iff_imp.mp (hle (p.mate i)) hj)
          k (Bool.le_iff_imp.mp (hle k) hk)
      · intro hk
        rcases hk with hk | hk
        · exact (congrArg d hk).trans hi
        · exact (congrArg d hk).trans hj
    · left
      intro i
      cases hdi : d i with
      | false => rfl
      | true => exact (h ⟨i, hdi⟩).elim

omit [Fintype V] in
theorem piece_packing_iff_constant (e : Pairing (Port V r))
    (m : State V r) (b : Circuit e (localPairs m) → Bool)
    (h : Packing e (paint e m b)) (f : Port V r → Bool)
    (hle : f ≤ paint e m b) :
    Packing e f ↔ ∀ x y : Port V r,
      (Quot.mk _ x : Circuit e (localPairs m)) = Quot.mk _ y → f x = f y := by
  have hlocal (v : V) :
      SimpleAt (fun i => f (v,i)) ↔ Preserves (fun i => f (v,i)) (m v) := by
    exact piece_simple_iff_preserves (d := fun i => f (v,i))
      (m v) (h.2 v) ((paint_preserves e m b).2 v) (fun i => hle (v,i))
  constructor
  · intro hf
    have hrel (x y : Port V r)
        (hxy : e.mate x = y ∨ (localPairs m).mate x = y) : f x = f y := by
      rcases hxy with he | hp
      · exact (hf.1 x).symm.trans (congrArg f he)
      · have hmate : f ((localPairs m).mate x) = f x :=
          (hlocal x.1).mp (hf.2 x.1) x.2
        exact hmate.symm.trans (congrArg f hp)
    let g : Circuit e (localPairs m) → Bool := Quot.lift f hrel
    intro x y hxy
    exact congrArg g hxy
  · intro hconst
    constructor
    · intro x
      exact (hconst x (e.mate x) (Quot.sound (Or.inl rfl))).symm
    · intro v
      apply (hlocal v).mpr
      intro i
      exact (hconst (v,i) (v,(m v).mate i) (Quot.sound (Or.inr rfl))).symm

theorem piece_iff (e : Pairing (Port V r)) (m : State V r)
    (b : Circuit e (localPairs m) → Bool) (h : Packing e (paint e m b))
    (d : Port V r → Bool) :
    d ∈ pieces e (paint e m b) ↔ ∃ C, b C = true ∧ stripe e m C = d := by
  have hs (C : Circuit e (localPairs m)) (x : Port V r) :
      stripe e m C x = true ↔ (Quot.mk _ x : Circuit e (localPairs m)) = C := by
    simp [stripe]
  have hsle (C : Circuit e (localPairs m)) (hb : b C = true) :
      stripe e m C ≤ paint e m b := by
    intro x
    apply Bool.le_iff_imp.mpr
    intro hx
    exact (congrArg b ((hs C x).mp hx)).trans hb
  have hsp (C : Circuit e (localPairs m)) (hb : b C = true) :
      Packing e (stripe e m C) := by
    apply (piece_packing_iff_constant e m b h (stripe e m C) (hsle C hb)).mpr
    intro x y hxy
    exact congrArg (fun D : Circuit e (localPairs m) => decide (D = C)) hxy
  have hsub (f : Port V r → Bool) (hf : Packing e f) (hle : f ≤ paint e m b)
      (x : Port V r) (hx : f x = true) : stripe e m (Quot.mk _ x) ≤ f := by
    intro y
    apply Bool.le_iff_imp.mpr
    intro hy
    have hyx : (Quot.mk _ y : Circuit e (localPairs m)) = Quot.mk _ x :=
      (hs (Quot.mk _ x) y).mp hy
    exact ((piece_packing_iff_constant e m b h f hle).mp hf y x hyx).trans hx
  rw [pieces, Finset.mem_filter, and_iff_right (Finset.mem_univ d)]
  constructor
  · rintro ⟨⟨hd, ⟨x, hx⟩, hmin⟩, hle⟩
    let C : Circuit e (localPairs m) := Quot.mk _ x
    have hb : b C = true := Bool.le_iff_imp.mp (hle x) hx
    refine ⟨C, hb, hmin (stripe e m C) (hsp C hb) (hsub d hd hle x hx) ?_⟩
    exact ⟨x, (hs C x).mpr rfl⟩
  · rintro ⟨C, hb, hCd⟩
    subst d
    refine ⟨⟨hsp C hb, ?_, ?_⟩, hsle C hb⟩
    · obtain ⟨x, hx⟩ := Quot.mk_surjective C
      exact ⟨x, (hs C x).mpr hx⟩
    · rintro f hf hle ⟨x, hx⟩
      have he : (Quot.mk _ x : Circuit e (localPairs m)) = C :=
        (hs C x).mp (Bool.le_iff_imp.mp (hle x) hx)
      apply le_antisymm hle
      have hinc := hsub f hf (le_trans hle (hsle C hb)) x hx
      rw [he] at hinc
      exact hinc

omit [Fintype V] in
theorem stripe_inj (e : Pairing (Port V r)) (m : State V r) :
    Function.Injective (stripe e m) := by
  intro C D h
  obtain ⟨x,rfl⟩ := Quot.mk_surjective C
  have he := congrFun h x
  simp [stripe] at he
  exact he

theorem atom_verts (e : Pairing (Port V r)) (m : State V r)
    (C : Circuit e (localPairs m)) (hp : Packing e (stripe e m C))
    (T : Finset V) :
    ∑ v ∈ T, atom e m C v = ((T ∩ verts (stripe e m C)).card : ℝ) := by
  have h (v : V) : atom e m C v = if v ∈ verts (stripe e m C) then 1 else 0 :=
    visit_verts e m (fun D => decide (D = C)) hp v
  simp_rw [h]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

theorem edge_caps_iff (e : Pairing (Port V r)) (m : State V r) (M L : ℕ)
    (b : Circuit e (localPairs m) → Bool) :
    Capped e m M L b ↔ EdgeCaps e M L (paint e m b) := by
  rw [Capped, paint_simple, EdgeCaps]
  refine and_congr_right fun hp => ?_
  have hn : Nat.card {C // b C = true} = (pieces e (paint e m b)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_bij (fun C _ => stripe e m C)
    · exact fun C h => (piece_iff e m b hp _).mpr ⟨C, (Finset.mem_filter.mp h).2,rfl⟩
    · exact fun _ _ _ _ h => stripe_inj e m h
    · intro d hd
      obtain ⟨C,hC,rfl⟩ := (piece_iff e m b hp d).mp hd
      exact ⟨C,by simp [hC],rfl⟩
  rw [hn]
  refine and_congr_right fun _ => ?_
  have len (C) (hC : b C = true) :
      (∑ v, atom e m C v) ≤ L ↔ (verts (stripe e m C)).card ≤ L := by
    have hd := (piece_iff e m b hp _).mpr ⟨C,hC,rfl⟩
    rw [atom_verts e m C (Finset.mem_filter.mp hd).2.1.1, Finset.univ_inter]
    exact Nat.cast_le
  constructor
  · intro h d hd
    obtain ⟨C,hC,rfl⟩ := (piece_iff e m b hp d).mp hd
    exact (len _ hC).mp (h C hC)
  · intro h C hC
    exact (len _ hC).mpr (h _ ((piece_iff e m b hp _).mpr ⟨C,hC,rfl⟩))

theorem compatible_weight (e : Pairing (Port V r)) {c : Port V r → Bool}
    (h : Packing e c) :
    (card {m // Compatible c m} : ℝ) / card (State V r) =
      (1 / ((2 : ℝ) * r - 1)) ^ (verts c).card := by
  let q := 1 / ((2 : ℝ) * r - 1)
  calc
    _ = ∏ v, localProb (fun i => c (v,i)) := by
      rw [compatible_card, Fintype.card_fun]
      simp only [localProb, Finset.prod_mul_distrib, Nat.cast_prod, Nat.cast_pow,
        Finset.prod_const, Finset.card_univ, div_eq_mul_inv, inv_pow]
    _ = ∏ _v ∈ verts c, q := by
      rw [verts, Finset.prod_filter]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [local_simple _ (h.2 v)]
      simp only [siteWeight, q]
      split
      · next hv => simp [hv]
      · next hv =>
        push Not at hv
        obtain ⟨i,hi⟩ := hv
        rw [ite_eq_left ⟨i,by simpa using hi⟩]
    _ = _ := Finset.prod_const _

omit [Fintype V] in
theorem paint_inj (e : Pairing (Port V r)) (m : State V r) :
    Function.Injective (paint e m) := by
  intro b d h
  funext C
  obtain ⟨x,rfl⟩ := Quot.mk_surjective C
  exact congrFun h x

omit [Fintype V] in
theorem compatible_mark (e : Pairing (Port V r)) (m : State V r)
    {c : Port V r → Bool} (hc : EdgeColor e c) (hm : Compatible c m) :
    ∃ b, paint e m b = c := by
  refine ⟨Quot.lift c ?_,rfl⟩
  rintro x _ (rfl|rfl)
  · exact (hc x).symm
  · exact (hm x.1 x.2).symm

theorem capped_expansion (e : Pairing (Port V r)) (M L : ℕ) :
    packMean e M L = ∑ c : {c // EdgeCaps e M L c},
      (1 / ((2 : ℝ) * r - 1)) ^ (verts c.val).card := by
  let A := {c // EdgeCaps e M L c}
  have state (m : State V r) :
      (Nat.card {b // Capped e m M L b} : ℝ) =
      ∑ c : A, if Compatible c.val m then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card]
    congr 1
    let f : {b // Capped e m M L b} → {c : A // Compatible c.val m} :=
      fun b => ⟨⟨paint e m b.val,(edge_caps_iff e m M L _).mp b.property⟩,
        (paint_preserves e m b.val).2⟩
    apply Fintype.card_congr
    apply Equiv.ofBijective f
    constructor
    · intro b d h
      exact Subtype.ext (paint_inj e m (congrArg (fun u => u.val.val) h))
    · rintro ⟨⟨c,hc⟩,hm⟩
      obtain ⟨b,rfl⟩ := compatible_mark e m hc.1.1 hm
      exact ⟨⟨b,(edge_caps_iff e m M L _).mpr hc⟩,rfl⟩
  unfold packMean
  simp_rw [state]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← div_eq_mul_inv]
  exact compatible_weight e c.property.1

end CircuitPorts

/- Continue Edges.lean with disjoint packing extensions. -/
noncomputable section
open scoped Classical
open Fintype
namespace CircuitPorts

variable {V : Type} {r : ℕ} [Fintype V]

def Extension (e : Pairing (Port V r)) (L K B : ℕ)
    (c d : Port V r → Bool) : Prop :=
  EdgeCaps e K B d ∧ Disjoint (verts c) (verts d) ∧
    ∀ u ∈ pieces e d, L < (verts u).card

def joinBits (c d : Port V r → Bool) (x : Port V r) := c x || d x

abbrev Augment (e : Pairing (Port V r)) (M L K B : ℕ) :=
  Σ c : {c // EdgeCaps e M L c}, {d // Extension e L K B c.val d}

theorem parts_union (e : Pairing (Port V r)) (c d : Port V r → Bool)
    (hc : Packing e c) (hd : Packing e d) (hs : Disjoint (verts c) (verts d)) :
    Packing e (joinBits c d) ∧ pieces e (joinBits c d) = pieces e c ∪ pieces e d ∧
      (verts (joinBits c d)).card = (verts c).card + (verts d).card := by
  have side (v : V) : (∀ i, c (v,i) = false) ∨ (∀ i, d (v,i) = false) := by
    by_cases hv : v ∈ verts c
    · have hv' : v ∉ verts d := Finset.disjoint_left.mp hs hv
      right
      simpa [verts] using hv'
    · left
      simpa [verts] using hv
  have sub_iff (a b : Port V r → Bool) :
      a ≤ b ↔ ∀ x, a x = true → b x = true := by
    change (∀ x, a x ≤ b x) ↔ _
    apply forall_congr'
    intro x
    exact Bool.le_iff_imp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [joinBits, hc.1 x, hd.1 x]
  · intro v
    rcases side v with hz | hz
    · simpa [joinBits, hz] using hd.2 v
    · simpa [joinBits, hz] using hc.2 v
  · apply Finset.ext
    intro u
    have mem (a : Port V r → Bool) : u ∈ pieces e a ↔
        Single e u ∧ (∀ x, u x = true → a x = true) := by
      rw [pieces, Finset.mem_filter, and_iff_right (Finset.mem_univ u), sub_iff]
    rw [Finset.mem_union, mem, mem, mem]
    constructor
    · rintro ⟨hu, hle⟩
      have cover (x : Port V r) (hx : u x = true) :
          c x = true ∨ d x = true := by
        simpa [joinBits] using hle x hx
      by_cases hit : ∃ x, u x = true ∧ c x = true
      · let f : Port V r → Bool := fun x => u x && c x
        have memf (x : Port V r) : f x = true ↔ u x = true ∧ c x = true := by
          simp [f]
        have hf : Packing e f := by
          constructor
          · intro x
            simp only [f, hu.1.1 x, hc.1 x]
          · intro v
            rcases side v with hz | hz
            · left
              intro i
              simp [f, hz]
            · have hsame (i : Slot r) : f (v,i) = u (v,i) := by
                cases hi : u (v,i) with
                | false => simp [f, hi]
                | true =>
                  have hci : c (v,i) = true := by
                    simpa [hz] using cover (v,i) hi
                  exact (memf (v,i)).mpr ⟨hi, hci⟩
              simpa only [hsame] using hu.1.2 v
        have hfu : f ≤ u :=
          (sub_iff f u).mpr fun x hx => ((memf x).mp hx).1
        obtain ⟨x, hx⟩ := hit
        have heq : f = u := hu.2.2 f hf hfu ⟨x, (memf x).mpr hx⟩
        left
        refine ⟨hu, ?_⟩
        rw [← heq]
        exact fun y hy => ((memf y).mp hy).2
      · right
        refine ⟨hu, ?_⟩
        intro x hx
        exact (cover x hx).resolve_left (fun hcx => hit ⟨x, hx, hcx⟩)
    · rintro (⟨hu, huc⟩ | ⟨hu, hud⟩)
      · refine ⟨hu, ?_⟩
        intro x hx
        simp [joinBits, huc x hx]
      · refine ⟨hu, ?_⟩
        intro x hx
        simp [joinBits, hud x hx]
  · have hverts : verts (joinBits c d) = verts c ∪ verts d := by
      apply Finset.ext
      intro v
      rcases side v with hz | hz <;> simp [verts, joinBits, hz]
    rw [hverts, Finset.card_union_of_disjoint hs]

theorem cover_piece (e : Pairing (Port V r)) {c : Port V r → Bool} (h : Packing e c)
    (x : Port V r) (hx : c x = true) : ∃ u ∈ pieces e c, u x = true := by
  have hr : 1 < (2 : ℝ)*r := by
    have hslot := x.2.isLt
    exact_mod_cast (show 1 < 2*r by omega)
  have hc : 0 < (card {m // Compatible c m} : ℝ) / card (State V r) := by
    rw [compatible_weight e h]
    exact pow_pos (div_pos one_pos (sub_pos.mpr hr)) _
  have hne : 0 < card {m // Compatible c m} := Nat.cast_pos.mp
    (pos_of_mul_pos_left (by rw [← div_eq_mul_inv]; exact hc)
      (inv_nonneg.mpr (Nat.cast_nonneg (card (State V r)) : (0 : ℝ) ≤ _)))
  obtain ⟨⟨m,hm⟩⟩ := Fintype.card_pos_iff.mp hne
  obtain ⟨b,rfl⟩ := compatible_mark e m h.1 hm
  refine ⟨stripe e m (Quot.mk _ x), (piece_iff e m b h _).mpr ⟨_,hx,rfl⟩,?_⟩
  exact decide_eq_true rfl

theorem cap_size (e : Pairing (Port V r)) (M L : ℕ) {c : Port V r → Bool}
    (h : EdgeCaps e M L c) : (verts c).card ≤ M * L := by
  have hs : verts c ⊆ (pieces e c).biUnion verts := by
    intro v hv
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨u,hu,hx⟩ := cover_piece e h.1 (v,i) hi
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hx⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun u hu => h.2.2 u hu).trans ?_
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right L h.2.1

private theorem equal_from_parts (e : Pairing (Port V r)) {a b : Port V r → Bool}
    (ha : Packing e a) (hb : Packing e b) (h : pieces e a = pieces e b) : a = b := by
  have aux {c d} (hc : Packing e c) (he : pieces e c = pieces e d) : c ≤ d := by
    intro x
    apply Bool.le_iff_imp.mpr
    intro hx
    obtain ⟨u,hu,hu'⟩ := cover_piece e hc x hx
    rw [he] at hu
    exact Bool.le_iff_imp.mp ((Finset.mem_filter.mp hu).2.2 x) hu'
  exact le_antisymm (aux ha h) (aux hb h.symm)

theorem recover_parts (e : Pairing (Port V r)) (M L K B : ℕ) :
    Function.Injective (fun a : Augment e M L K B => joinBits a.1.val a.2.val) := by
  have split (a : Augment e M L K B) (u : Port V r → Bool) :
      (u ∈ pieces e a.1.val ↔
        u ∈ pieces e (joinBits a.1.val a.2.val) ∧ (verts u).card ≤ L) ∧
      (u ∈ pieces e a.2.val ↔
        u ∈ pieces e (joinBits a.1.val a.2.val) ∧ L < (verts u).card) := by
    rw [(parts_union e _ _ a.1.property.1 a.2.property.1.1 a.2.property.2.1).2.1,
      Finset.mem_union]
    have hs := a.1.property.2.2 u
    have hl := a.2.property.2.2 u
    grind
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ h
  change joinBits a b = joinBits c d at h
  have aux (u) := split ⟨⟨a,ha⟩,⟨b,hb⟩⟩ u
  have aux' (u) := split ⟨⟨c,hc⟩,⟨d,hd⟩⟩ u
  have first : a = c := by
    apply equal_from_parts e ha.1 hc.1
    apply Finset.ext
    intro u
    refine (aux u).1.trans (Iff.trans ?_ (aux' u).1.symm)
    change (_ ∈ pieces e (joinBits a b) ∧ _) ↔ (_ ∈ pieces e (joinBits c d) ∧ _)
    rw [h]
  have second : b = d := by
    apply equal_from_parts e hb.1.1 hd.1.1
    apply Finset.ext
    intro u
    refine (aux u).2.trans (Iff.trans ?_ (aux' u).2.symm)
    change (_ ∈ pieces e (joinBits a b) ∧ _) ↔ (_ ∈ pieces e (joinBits c d) ∧ _)
    rw [h]
  subst c d
  rfl

theorem trace_extension (e : Pairing (Port V r)) (M L K B J : ℕ)
    (a : Augment e M L K B) (m : State V r) (b : Circuit e (localPairs m) → Bool)
    (hb : paint e m b = joinBits a.1.val a.2.val) (T : Finset V)
    (hg : CircuitSample.goodSample T (verts a.1.val) (pieces e a.2.val) verts J) :
    TraceOK e m T K J b := by
  have hj := parts_union e _ _ a.1.property.1 a.2.property.1.1 a.2.property.2.1
  rw [← hb] at hj
  have new (C) (hc : b C = true) (ht : Hits e m T C) :
      stripe e m C ∈ pieces e a.2.val := by
    have hmem := (piece_iff e m b hj.1 _).mpr ⟨C,hc,rfl⟩
    rw [hj.2.1, Finset.mem_union] at hmem
    refine hmem.resolve_left fun ho => ?_
    obtain ⟨⟨v,i⟩,rfl⟩ := ht
    have he := (Finset.mem_filter.mp ho).2.2 (v.val,i)
    have hi : a.1.val (v.val,i) = true := Bool.le_iff_imp.mp he (decide_eq_true rfl)
    exact Finset.disjoint_left.mp hg.1 v.property
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩)
  refine ⟨fun v => (paint_simple e m b).mpr hj.1 v.val,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    refine le_trans ?_ a.2.property.1.2.1
    apply Finset.card_le_card_of_injOn (stripe e m)
    · intro C hC
      exact new C (Finset.mem_filter.mp hC).2.1 (Finset.mem_filter.mp hC).2.2
    · exact (stripe_inj e m).injOn
  · intro C hc ht
    have hC := new C hc ht
    calc
      _ = ∑ v ∈ T, atom e m C v :=
        (Finset.sum_subtype T (p := fun v => v ∈ T) (fun _ => Iff.rfl) (atom e m C)).symm
      _ = _ := atom_verts e m C (Finset.mem_filter.mp hC).2.1.1 T
      _ ≤ _ := Nat.cast_le.mpr (hg.2 _ hC)

end CircuitPorts

/- Continue Extensions.lean with the finite sampling inequality. -/
noncomputable section
open scoped Classical
open Fintype
namespace CircuitPorts

variable {V : Type} {r : ℕ} [Fintype V]

def mass (c : Port V r → Bool) : ℝ :=
  (1 / ((2 : ℝ) * r - 1)) ^ (verts c).card

def addMass (e : Pairing (Port V r)) (L K B : ℕ) (c : Port V r → Bool) : ℝ :=
  ∑ d : {d // Extension e L K B c d}, mass d.val

def survival (n t M L K J : ℕ) (p : ℝ) : ℝ :=
  1 - 2 * (t * ((M * L : ℕ) : ℝ) / n) - K * Real.exp (-(p ^ 2 * J / 4))

variable {e : Pairing (Port V r)} {M L K B J : ℕ}

private def eligible (J : ℕ) (T : Finset V) (a : Augment e M L K B) :=
  CircuitSample.goodSample T (verts a.1.val) (pieces e a.2.val) verts J

private def agreed (m : State V r) (a : Augment e M L K B) :=
  Compatible (joinBits a.1.val a.2.val) m

private theorem inject_marks (e : Pairing (Port V r)) (M L K B J : ℕ)
    (T : Finset V) (m : State V r) :
    (∑ a : Augment e M L K B, (if eligible J T a then (1 : ℝ) else 0) *
      (if agreed m a then (1 : ℝ) else 0)) ≤ (Nat.card {b // TraceOK e m T K J b} : ℝ) := by
  let Q := fun a : Augment e M L K B => eligible J T a ∧ agreed m a
  have eq (a : Augment e M L K B) : (if eligible J T a then (1 : ℝ) else 0) *
      (if agreed m a then (1 : ℝ) else 0) = if Q a then 1 else 0 := by
    by_cases h : eligible J T a <;> simp [Q,h]
  simp_rw [eq]
  rw [Finset.sum_boole, ← Fintype.card_subtype,Nat.card_eq_fintype_card, Nat.cast_le]
  have chooseMark (z : Subtype Q) : ∃ b, paint e m b = joinBits z.val.1.val z.val.2.val :=
    compatible_mark e m (parts_union e _ _ z.val.1.property.1 z.val.2.property.1.1
      z.val.2.property.2.1).1.1 z.property.2
  let send : Subtype Q → {b // TraceOK e m T K J b} := fun z =>
    ⟨(chooseMark z).choose, trace_extension e M L K B J z.val m _
      (chooseMark z).choose_spec T z.property.1⟩
  refine Fintype.card_le_of_injective send fun x y h => Subtype.ext ?_
  apply recover_parts e M L K B
  exact (chooseMark x).choose_spec.symm.trans
    ((congrArg (fun z => paint e m z.val) h).trans (chooseMark y).choose_spec)

private theorem mean_agreed (a : Augment e M L K B) :
    (∑ m : State V r, if agreed m a then (1 : ℝ) else 0) / card (State V r) =
      mass a.1.val * mass a.2.val := by
  have h := parts_union e _ _ a.1.property.1 a.2.property.1.1 a.2.property.2.1
  rw [Finset.sum_boole, ← Fintype.card_subtype]
  exact (compatible_weight e h.1).trans (by rw [h.2.2, pow_add]; rfl)

private theorem sample_eligible (a : Augment e M L K B) (t J : ℕ)
    (hn : 0 < card V) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hB : t * (B : ℝ) / card V ≤ (1 - p) * J) :
    (Nat.choose (card V) t : ℝ) * survival (card V) t M L K J p ≤
    ∑ T ∈ (Finset.univ : Finset V).powersetCard t, if eligible J T a then (1 : ℝ) else 0 := by
  refine le_trans ?_ (CircuitSample.survive t J hn (verts a.1.val)
    (pieces e a.2.val) verts p hp hp' ?_)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (cap_size e M L a.1.property)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (by norm_num)))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.2.property.1.2.1) (Real.exp_pos _).le)
  · intro u hu
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (a.2.property.1.2.2 u hu)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB

theorem carry (e : Pairing (Port V r)) (M L K B J t : ℕ)
    (hn : 0 < card V) (ht : t ≤ card V)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hB : t * (B : ℝ) / card V ≤ (1 - p) * J)
    (G : ∀ T : Finset V, State {v // v ∉ T} r → Pairing (Port (↥T) r))
    (hG : ∀ T o, Induced e T o (G T o)) :
    survival (card V) t M L K J p *
      (∑ c : {c // EdgeCaps e M L c}, mass c.val * addMass e L K B c.val) ≤
    (∑ T ∈ (Finset.univ : Finset V).powersetCard t,
      (∑ o : State {v // v ∉ T} r, (2 : ℝ) ^ Nat.card (Closed e T o) *
        packMean (G T o) K J) / card (State {v // v ∉ T} r)) / Nat.choose (card V) t := by
  let w (a : Augment e M L K B) := mass a.1.val * mass a.2.val
  let f (T : Finset V) (a : Augment e M L K B) : ℝ := if eligible J T a then 1 else 0
  have hw (a : Augment e M L K B) : 0 ≤ w a := by
    unfold w
    rw [← mean_agreed a]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _)
  have fixed (T : Finset V) :
      (∑ a, f T a * w a) ≤
      (∑ o : State {v // v ∉ T} r, (2 : ℝ) ^ Nat.card (Closed e T o) *
        packMean (G T o) K J) / card (State {v // v ∉ T} r) := by
    rw [cap_average e T (G T) (hG T)]
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun m _ => inject_marks e M L K B J T m) (Nat.cast_nonneg _))
    apply le_of_eq
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv, mean_agreed a]
  have hwSum : (∑ c : {c // EdgeCaps e M L c}, mass c.val * addMass e L K B c.val) =
      ∑ a, w a := by
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
  rw [hwSum,le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos ht))]
  refine le_trans ?_ (Finset.sum_le_sum fun T _ => fixed T)
  rw [Finset.sum_comm, mul_comm _ (Nat.cast _), ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sample_eligible a t J hn p hp hp' hB) (hw a)

end CircuitPorts
