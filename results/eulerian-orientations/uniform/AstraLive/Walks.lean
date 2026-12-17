import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic

noncomputable section
open scoped Classical
open Fintype
namespace PortSpectrum

variable {V P : Type} [Fintype P]

def nb (v : P → V) (e : Equiv.Perm P) : Matrix P P ℂ :=
  Matrix.of fun p y => if v (e.symm y) = v p ∧ e.symm y ≠ p then 1 else 0

def follows (v : P → V) (e : Equiv.Perm P) (p y : P) :=
  v (e.symm y) = v p ∧ e.symm y ≠ p

def closed (v : P → V) (e : Equiv.Perm P) : List P → Prop
  | [] => False
  | p :: l => List.IsChain (follows v e) (p :: (l ++ [p]))

def words (P : Type) [Fintype P] (k : ℕ) : Finset (List P) :=
  Finset.univ.map (⟨fun w : List.Vector P k => w.val, Subtype.val_injective⟩)

def walks (v : P → V) (e : Equiv.Perm P) (k : ℕ) :=
  (words P k).filter (closed v e)

theorem mem_words (k : ℕ) (l : List P) : l ∈ words P k ↔ l.length = k := by
  rw [words,Finset.mem_map]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact x.property
  · exact fun h => ⟨⟨l,h⟩,Finset.mem_univ _,rfl⟩

theorem mem_walks (v : P → V) (e : Equiv.Perm P) (k : ℕ) (l : List P) :
    l ∈ walks v e k ↔ l.length = k ∧ closed v e l := by
  rw [walks,Finset.mem_filter,mem_words]

theorem cons_sum (k : ℕ) (f : List P → ℂ) :
    (∑ l ∈ words P (k+1), f l) = ∑ p : P, ∑ l ∈ words P k, f (p :: l) := by
  trans ∑ x ∈ (Finset.univ : Finset P) ×ˢ (words P k), f (x.1 :: x.2)
  · symm
    refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ ?_
    · intro x hx
      have h := (mem_words k x.2).mp (Finset.mem_product.mp hx).2
      rw [mem_words, List.length_cons, h]
    · intro a _ b _ h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
    · intro l hl
      rw [mem_words] at hl
      cases l with
      | nil => simp at hl
      | cons p l =>
        have h : l ∈ words P k := (mem_words k l).mpr (Nat.succ.inj hl)
        exact ⟨(p, l), Finset.mem_product.mpr ⟨Finset.mem_univ p, h⟩, rfl⟩
    · intro x _
      rfl
  · rw [Finset.sum_product]

theorem entry (v : P → V) (e : Equiv.Perm P) (k : ℕ) (p y : P) :
    (nb v e ^ (k+1)) p y =
      ((words P k).filter fun l => List.IsChain (follows v e) (p :: (l ++ [y]))).card := by
  induction k generalizing p with
  | zero =>
    have hw : words P 0 = {[]} := by ext l; simp [mem_words]
    rw [hw,← Finset.sum_boole,Finset.sum_singleton, pow_one]
    by_cases h : follows v e p y <;> unfold follows at h <;> simp [nb,follows,h]
  | succ k ih =>
    rw [pow_succ' _ (k+1),Matrix.mul_apply, ← Finset.sum_boole,cons_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih, ← Finset.sum_boole,Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have ha : nb v e p a = if follows v e p a then 1 else 0 := by
      unfold follows
      simp [nb]
    rw [ha]
    by_cases hp : follows v e p a <;>
      by_cases hl : List.IsChain (follows v e) (a :: (l ++ [y])) <;>
      simp [List.isChain_cons_cons,hp,hl]

theorem walk_trace (v : P → V) (e : Equiv.Perm P) (k : ℕ) :
    (nb v e ^ (k+1)).trace = ((walks v e (k+1)).card : ℂ) := by
  rw [Matrix.trace, walks, ← Finset.sum_boole,cons_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply,entry, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : List.IsChain (follows v e) (p :: (l ++ [p])) <;> simp only [closed,h,ite_true,ite_false]

end PortSpectrum

noncomputable section
open scoped Classical
namespace PortSpectrum

variable {V P : Type}

/-- Lists record successive arrivals. Only the seam can reverse. -/
def returnsAt (v : P → V) (e : Equiv.Perm P) (i : V) (l : List P) : Prop :=
  List.IsChain (follows v e) l ∧
    ∃ p y : P, l.head? = some p ∧ l.getLast? = some y ∧
      v (e.symm p) = i ∧ v y = i

private theorem move_start (v : P → V) (e : Equiv.Perm P) (a b : List P)
    (h : closed v e (a ++ b)) : closed v e (b ++ a) := by
  cases a with
  | nil => simpa using h
  | cons p a =>
    cases b with
    | nil => simpa using h
    | cons q b =>
      simp only [List.cons_append, closed, List.append_assoc] at h ⊢
      exact (List.isChain_cons_split (l₁ := b)).mpr
        ((List.isChain_cons_split (l₁ := a)).mp h).symm

private theorem duplicate (v : P → V) (l : List P) (hd : ¬ (l.map v).Nodup) :
    ∃ a p b q c, l = a ++ p :: (b ++ q :: c) ∧ v p = v q ∧
      ((b ++ [q]).map v).Nodup := by
  induction l with
  | nil => simp at hd
  | cons p l ih =>
    by_cases h : (l.map v).Nodup
    · have hp : v p ∈ l.map v := by simpa [List.nodup_cons,h] using hd
      obtain ⟨q,hq,hq'⟩ := List.mem_map.mp hp
      obtain ⟨b,c,rfl⟩ := List.append_of_mem hq
      refine ⟨[],p,b,q,c,rfl,hq'.symm,?_⟩
      have ha : b ++ q :: c = (b ++ [q]) ++ c := by simp
      rw [ha,List.map_append] at h
      exact (List.nodup_append.mp h).1
    · obtain ⟨a,x,b,y,c,hl,he,hb⟩ := ih h
      exact ⟨p::a,x,b,y,c,by rw [hl]; rfl,he,hb⟩

private theorem segment (v : P → V) (e : Equiv.Perm P) (p q : P) (l : List P)
    (h : List.IsChain (follows v e) (p :: (l ++ [q]))) (he : v p = v q) :
    returnsAt v e (v p) (l ++ [q]) := by
  have hh := (List.isChain_cons.mp h).1
  refine ⟨h.tail,?_⟩
  obtain ⟨y,hy⟩ : ∃ y, (l ++ [q]).head? = some y := by cases l <;> simp
  exact ⟨y,q,hy,List.getLast?_concat,(hh y hy).1,he.symm⟩

theorem strip (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (hf : ∀ p, e p ≠ p) (i : V) (l : List P)
    (h : returnsAt v e i l) (hn : ¬closed v e l) :
    ∃ p u, l = p :: (u ++ [e p]) ∧ returnsAt v e (v p) u ∧ ¬(l.map v).Nodup := by
  have lastInfo (a : P) (s : List P) :
      ∃ (t : List P) (z : P), a :: s = t ++ [z] ∧
        (a :: s).getLast? = some z ∧
        ∀ c : P, List.IsChain (follows v e) (a :: (s ++ [c])) ↔
          List.IsChain (follows v e) (a :: s) ∧ follows v e z c := by
    induction s generalizing a with
    | nil =>
      refine ⟨[], a, rfl, rfl, ?_⟩
      intro c
      simp [List.isChain_cons_cons]
    | cons b s ih =>
      obtain ⟨t, z, ht, hz, hstep⟩ := ih b
      refine ⟨a :: t, z, congrArg (List.cons a) ht, hz, ?_⟩
      intro c
      simp only [List.cons_append, List.isChain_cons_cons, hstep, and_assoc]
  obtain ⟨hc, p, y, hp, hy, hstart, hend⟩ := h
  cases l with
  | nil => simp at hp
  | cons a t =>
    change some a = some p at hp
    have hap : a = p := Option.some.inj hp
    subst a
    obtain ⟨s, z, hs, hz, hsnoc⟩ := lastInfo p t
    have hzy : z = y := Option.some.inj (hz.symm.trans hy)
    subst z
    have hrev : e.symm p = y := by
      by_contra hne
      apply hn
      exact (hsnoc p).mpr ⟨hc, hstart.trans hend.symm, hne⟩
    have hey : y = e p := by
      apply e.injective
      rw [← hrev, e.apply_symm_apply, he p]
    rw [hey] at hs
    cases s with
    | nil =>
      change p :: t = [e p] at hs
      exact (hf p (List.cons.inj hs).1.symm).elim
    | cons d u =>
      change p :: t = d :: (u ++ [e p]) at hs
      have ht : t = u ++ [e p] := (List.cons.inj hs).2
      rw [ht] at hc ⊢
      cases u with
      | nil =>
        change List.IsChain (follows v e) [p, e p] at hc
        rw [List.isChain_cons_cons] at hc
        exact (hc.1.2 (e.symm_apply_apply p)).elim
      | cons b r =>
        change List.IsChain (follows v e) (p :: b :: (r ++ [e p])) at hc
        rw [List.isChain_cons_cons] at hc
        obtain ⟨t', w, ht', hw, hsnoc'⟩ := lastInfo b r
        obtain ⟨hmid, hback⟩ := (hsnoc' (e p)).mp hc.2
        have hv : v w = v p := by
          rw [← hback.1, e.symm_apply_apply]
        refine ⟨p, b :: r, rfl, ⟨hmid, b, w, rfl, hw, hc.1.1, hv⟩, ?_⟩
        intro hd
        have hmem : w ∈ b :: r := by
          rw [ht']
          simp
        have hmem' : w ∈ (b :: r) ++ [e p] :=
          List.mem_append.mpr (Or.inl hmem)
        rw [List.map_cons, List.nodup_cons] at hd
        exact hd.1 (List.mem_map.mpr ⟨w, hmem', hv⟩)

theorem split_walk (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (hf : ∀ p, e p ≠ p) (l : List P) (hl : closed v e l) (hd : ¬(l.map v).Nodup) :
    ∃ (i : V) (u w : List P) (k : ℕ), k < l.length ∧ (u ++ w).rotate k = l ∧
      returnsAt v e i u ∧ closed v e u ∧ (u.map v).Nodup ∧ returnsAt v e i w := by
  obtain ⟨a,p,b,q,c,rfl,hpq,hb⟩ := duplicate v l hd
  have hr := move_start v e a (p :: (b ++ q :: c)) hl
  simp only [List.cons_append, closed, List.append_assoc] at hr
  obtain ⟨hu,hw⟩ := List.isChain_cons_split.mp hr
  have hret := segment v e p q b hu hpq
  have hret' := segment v e q p (c ++ a) (by simpa using hw) hpq.symm
  rw [← hpq] at hret'
  refine ⟨v p,b ++ [q],(c ++ a) ++ [p],(b ++ q :: c).length,?_,?_,hret,?_,hb,hret'⟩
  · simp only [List.length_append,List.length_cons]; omega
  · rw [show b ++ [q] ++ ((c ++ a) ++ [p]) = (b ++ q :: c) ++ (a ++ [p]) by simp,
      List.rotate_append_length_eq]
    simp
  · by_contra hn
    obtain ⟨_,_,_,_,hn'⟩ := strip v e he hf _ _ hret hn
    exact hn' hb

end PortSpectrum
