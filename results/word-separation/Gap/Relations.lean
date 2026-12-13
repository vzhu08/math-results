module

public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Basic

@[expose] public section
namespace Gap

/-- Binary relations multiplied in reading order. -/
@[ext] structure Rel (V : Type) where
  edge : V → V → Prop

variable {V : Type}

instance : Mul (Rel V) := ⟨fun r s => ⟨fun x z => ∃ y, r.edge x y ∧ s.edge y z⟩⟩
instance : One (Rel V) := ⟨⟨Eq⟩⟩

theorem step {r s : Rel V} {x y : V} :
    (r*s).edge x y ↔ ∃ z, r.edge x z ∧ s.edge z y := Iff.rfl

instance : Monoid (Rel V) where
  mul_assoc r s t := by
    ext x y
    simp only [step]
    constructor
    · rintro ⟨z, ⟨w,a,b⟩,c⟩
      exact ⟨w,a,z,b,c⟩
    · rintro ⟨w,a,z,b,c⟩
      exact ⟨z,⟨w,a,b⟩,c⟩
  one_mul r := by
    ext x y
    change (∃ z, x = z ∧ r.edge z y) ↔ _
    simp
  mul_one r := by
    ext x y
    change (∃ z, r.edge x z ∧ z = y) ↔ _
    simp

instance [Finite V] : Finite (Rel V) :=
  Finite.of_injective Rel.edge (by rintro ⟨r⟩ ⟨s⟩ h; exact congrArg Rel.mk h)

def Closed (P : Rel V → Prop) := ∀ {a b : Rel V}, P a → P b → P (a*b)

def Two (P : Rel V → Prop) (z : Rel V) :=
  ∀ {x y u v}, z.edge x y → z.edge u v → ∃ r, P r ∧ r.edge x y ∧ r.edge u v

theorem power_mem {P : Rel V → Prop} (cl : Closed P) {r : Rel V}
    (hr : P r) {m : ℕ} (hm : 0 < m) : P (r^m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · simpa [h] using hr
    rw [pow_succ]
    exact cl (ih (by omega)) hr

theorem transport {P : Rel V → Prop} (cl : Closed P) {r s : Rel V}
    (hr : Two P r) (hs : Two P s) : Two P (r*s) := by
  intro x y u v h k
  obtain ⟨w, a, b⟩ := step.mp h
  obtain ⟨z, c, d⟩ := step.mp k
  obtain ⟨p, hp, px, pu⟩ := hr a c
  obtain ⟨q, hq, qx, qu⟩ := hs b d
  exact ⟨p*q,cl hp hq,step.mpr ⟨w,px,qx⟩,step.mpr ⟨z,pu,qu⟩⟩

theorem pairs_power {P : Rel V → Prop} (cl : Closed P) {r : Rel V}
    (hr : Two P r) {m : ℕ} (hm : 0 < m) : Two P (r^m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · simpa [h] using hr
    rw [pow_succ]
    exact transport cl (ih (by omega)) hr

/-- Idempotent positive powers exist without a quantitative exponent. -/
theorem stable [Finite V] (r : Rel V) :
    ∃ m : ℕ, 0 < m ∧ r^m * r^m = r^m := by
  obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => r^i)
  obtain ⟨i,j,lt,h⟩ : ∃ i j : ℕ, i < j ∧ r^i = r^j := by
    rcases lt_or_gt_of_ne hne with l | l
    · exact ⟨a,b,l,he⟩
    · exact ⟨b,a,l,he.symm⟩
  let d := j-i
  have hd : 0 < d := by unfold d; omega
  have period (k : ℕ) (hk : i ≤ k) : r^(k+d) = r^k := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_right_comm, pow_add, show i+d = j by unfold d; omega, ← h, pow_add]
  have repeatPeriod (k t : ℕ) (hk : i ≤ k) : r^(k+t*d) = r^k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, ← add_assoc, period _ (by omega), ih]
  have hm := Nat.mul_pos (Nat.succ_pos i) hd
  refine ⟨(i+1)*d,hm,?_⟩
  rw [← pow_add]
  apply repeatPeriod
  exact le_trans (Nat.le_succ i) (Nat.le_mul_of_pos_right _ hd)

/-- The elements sandwiched by an idempotent. -/
def corner (P : Rel V → Prop) (e : Rel V) : Set (Rel V) :=
  {r | P r ∧ e*r = r ∧ r*e = r}

theorem corner_closed {P : Rel V → Prop} (cl : Closed P) (e : Rel V) :
    Closed (fun r => r ∈ corner P e) := by
  rintro x y ⟨a,b,c⟩ ⟨d,f,g⟩
  exact ⟨cl a d,by rw [← mul_assoc,b],by rw [mul_assoc,g]⟩

theorem base [Finite V] {P : Rel V → Prop} (cl : Closed P) (ne : ∃ r, P r) :
    ∃ e, P e ∧ e*e = e ∧ ∀ t ∈ corner P e, ∃ m : ℕ, 0 < m ∧ t^m = e := by
  classical
  have ex : ∃ n : ℕ, ∃ e, P e ∧ e*e = e ∧ (corner P e).ncard = n := by
    obtain ⟨r, hr⟩ := ne
    obtain ⟨m,hm,h⟩ := stable r
    exact ⟨_, r^m, power_mem cl hr hm, h, rfl⟩
  obtain ⟨e,he,ee,hmin⟩ := Nat.find_spec ex
  refine ⟨e,he,ee,?_⟩
  intro t ht
  obtain ⟨m,hm,h⟩ := stable t
  let f := t^m
  obtain ⟨hf,ef,fe⟩ : f ∈ corner P e := power_mem (corner_closed cl e) ht hm
  have sub : corner P f ⊆ corner P e := by
    rintro x ⟨hx,fx,xf⟩
    refine ⟨hx,?_,?_⟩
    · calc
        e*x = e*(f*x) := by rw [fx]
        _ = x := by rw [← mul_assoc,ef,fx]
    · calc
        x*e = (x*f)*e := by rw [xf]
        _ = x := by rw [mul_assoc,fe,xf]
  have le : (corner P e).ncard ≤ (corner P f).ncard := by
    rw [hmin]
    exact Nat.find_min' ex ⟨f,hf,h,rfl⟩
  have eq := Set.eq_of_subset_of_ncard_le sub le
  have em : e ∈ corner P f := by rw [eq]; exact ⟨he,ee,ee⟩
  exact ⟨m,hm,fe.symm.trans em.2.1⟩

/-- An idempotent relation on a finite set factors every edge through a loop. -/
theorem loop [Finite V] {r : Rel V} (h : r*r = r) {x y : V} (xy : r.edge x y) :
    ∃ z, r.edge x z ∧ r.edge z z ∧ r.edge z y := by
  have tr {u v w} (a : r.edge u v) (b : r.edge v w) : r.edge u w := by
    have c : (r*r).edge u w := ⟨v,a,b⟩
    rwa [h] at c
  have split {u v} (a : r.edge u v) : ∃ w, r.edge u w ∧ r.edge w v :=
    step.mp (by rwa [h] : (r*r).edge u v)
  let X := {z : V // r.edge x z ∧ r.edge z y}
  obtain ⟨a,b,c⟩ := split xy
  have nxt (z : X) : ∃ v : X, r.edge z.val v.val := by
    obtain ⟨v,p,q⟩ := split z.property.2
    exact ⟨⟨v,tr z.property.1 p,q⟩,p⟩
  choose f hf using nxt
  let seq := fun i : ℕ => f^[i] (⟨a,b,c⟩ : X)
  have inc (i : ℕ) : r.edge (seq i).val (seq (i+1)).val := by
    simp only [seq, Function.iterate_succ_apply']
    exact hf _
  have climb (i j : ℕ) (l : i < j) : r.edge (seq i).val (seq j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases eq : i = j
      · subst j; exact inc i
      · exact tr (ih (by omega)) (inc j)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  refine ⟨(seq i).val,(seq i).property.1,?_,(seq i).property.2⟩
  rcases lt_or_gt_of_ne ne with l | l
  · simpa only [← eq] using climb i j l
  · simpa only [← eq] using climb j i l

end Gap
