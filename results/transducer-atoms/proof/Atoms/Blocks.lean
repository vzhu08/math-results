module

public import Atoms.Basic
public import Mathlib.Algebra.Group.Basic

@[expose] public section
namespace Atoms

/-- Two different blocks of the same positive length. -/
structure Pair where
  a : Word
  b : Word
  len : a.length = b.length
  ne : a ≠ b

theorem Pair.pos (p : Pair) : 0 < p.a.length := by
  have h := p.len
  by_contra! hn
  have ha := List.length_eq_zero_iff.mp (show p.a.length = 0 by omega)
  have hb := List.length_eq_zero_iff.mp (show p.b.length = 0 by omega)
  exact p.ne (ha.trans hb.symm)

def Pair.atBit (p : Pair) (b : Bool) := if b then p.b else p.a

@[simp] theorem Pair.len_bit (p : Pair) (b : Bool) :
    (p.atBit b).length = p.a.length := by cases b <;> simp [atBit,p.len]

inductive Made (p : Pair) : Word → Prop
  | nil : Made p []
  | left : Made p p.a
  | right : Made p p.b
  | app {u v} : Made p u → Made p v → Made p (u++v)

def Refines (p q : Pair) := Made p q.a ∧ Made p q.b

theorem Made.trans {p q : Pair} {w} (h : Made q w) (f : Refines p q) : Made p w := by
  induction h with
  | nil => exact .nil
  | left => exact f.1
  | right => exact f.2
  | app _ _ i j => exact .app i j

theorem Made.rep {p : Pair} {w} (h : Made p w) (n : ℕ) : Made p (copies w n) := by
  induction n with
  | zero => exact .nil
  | succ _ ih => exact .app h ih

variable {S : Type}

def Balanced (d : Delta S) (p : Pair) :=
  ∀ q : S, let s := go d q p.a
           go d q p.b = s ∧ go d s p.a = s ∧ go d s p.b = s ∧
           (out d s p.a).length = (out d s p.b).length

def Action (d : Delta S) (u : Word) : Function.End S := fun q => go d q u

theorem act_pair (d : Delta S) (u v : Word) :
    Action d (u++v) = Action d v * Action d u := by
  funext q
  exact go_app d q u v

theorem act_rep (d : Delta S) (u : Word) (n : ℕ) :
    Action d (copies u n) = Action d u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,act_pair,ih,pow_succ]

private theorem stable {V : Type} [Finite V] (r : Function.End V) :
    ∃ m : ℕ, 0 < m ∧ r^m * r^m = r^m := by
  classical
  let := Fintype.ofFinite V
  let : Finite (Function.End V) := inferInstanceAs (Finite (V → V))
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

private theorem neq_blocks {u v w z : Word} (hl : u.length = v.length) (e : u ≠ v) :
    u ++ w ≠ v ++ z := by
  intro h
  have k := congrArg (List.take u.length) h
  rw [List.take_left,hl,List.take_left] at k
  exact e k

private theorem neq_rep {u v : Word} (hl : u.length = v.length) (e : u ≠ v)
    {n} (hn : 0 < n) : copies u n ≠ copies v n := by
  cases n with
  | zero => omega
  | succ n => exact neq_blocks hl e

private theorem collision [Finite S] (d : Delta S) (p : Pair) :
    ∃ u v : Word, Made p u ∧ Made p v ∧ u ≠ v ∧ u.length = v.length ∧
      Action d u = Action d v := by
  obtain ⟨t,ht,he⟩ := stable (Action d p.a)
  let a := copies p.a t
  have ha : Made p a := Made.left.rep t
  have ea : Action d a * Action d a = Action d a := by
    unfold a
    rw [act_rep,he]
  refine ⟨a ++ (p.b ++ (a ++ a)),a ++ (a ++ (p.b ++ a)),
    .app ha (.app .right (.app ha ha)),.app ha (.app ha (.app .right ha)),?_,?_,?_⟩
  · intro bad
    have h := List.append_cancel_left bad
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hz' : a = p.a ++ copies p.a z := by unfold a; rw [hz,copies]
    simp only [hz',List.append_assoc] at h
    exact neq_blocks p.len.symm (Ne.symm p.ne) h
  · simp only [List.length_append]; omega
  · simp only [act_pair,ea]
    simp only [mul_assoc,ea]

/-- Refinement against one arbitrary finite-state machine. -/
theorem refine_pair [Finite S] (d : Delta S) (p : Pair) :
    ∃ q : Pair, Refines p q ∧ Balanced d q := by
  obtain ⟨u,v,hu,hv,ne,l,h⟩ := collision d p
  obtain ⟨r,hr,he⟩ := stable (Action d v)
  let x := copies u r
  let y := copies v r
  let e := Action d v ^ r
  have hx : Action d x = e := by unfold x e; rw [act_rep,h]
  have hy : Action d y = e := by unfold y e; rw [act_rep]
  have ex (q : S) : go d q x = e q := congrFun hx q
  have ey (q : S) : go d q y = e q := congrFun hy q
  have ee (q : S) : e (e q) = e q := congrFun he q
  have lxy : x.length = y.length := by simp [x,y,l]
  let b : Pair := ⟨x++y,y++x,by simp [Nat.add_comm],neq_blocks lxy (neq_rep l ne hr)⟩
  refine ⟨b,⟨.app (hu.rep r) (hv.rep r),.app (hv.rep r) (hu.rep r)⟩,?_⟩
  intro q
  simp only [b, go_app,out_app,ex,ey,ee,List.length_append,Nat.add_comm,and_self]

end Atoms
