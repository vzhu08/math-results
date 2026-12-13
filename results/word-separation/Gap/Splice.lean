module

public import Gap.Mask
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Gap
open Binary
variable {n k : ℕ}

/-- Use a single relation on a disjoint union to act on all n-state machines. -/
abbrev Space (n : ℕ) := Machine (Fin n) × Fin n

def allRuns (n : ℕ) (w : Word) : Rel (Space n) :=
  ⟨fun x y => x.1 = y.1 ∧ (run x.1 w).edge x.2 y.2⟩

theorem combine (n : ℕ) (u v : Word) :
    allRuns n (u++v) = allRuns n u * allRuns n v := by
  ext ⟨M,x⟩ ⟨N,y⟩
  simp only [step, allRuns, join]
  constructor
  · rintro ⟨rfl,z,h,g⟩
    exact ⟨(M,z),⟨rfl,h⟩,rfl,g⟩
  · rintro ⟨⟨D,z⟩,⟨e,h⟩,f,g⟩
    change M = D at e
    subst D
    exact ⟨f,z,h,g⟩

theorem all_many (n : ℕ) (w : Word) (m : ℕ) :
    allRuns n (many w m) = (allRuns n w)^m := by
  induction m with
  | zero =>
    rw [many,pow_zero]
    ext ⟨M,x⟩ ⟨N,y⟩
    change M = N ∧ (run M []).edge x y ↔ (M,x) = (N,y)
    simp
  | succ m ih => rw [many,combine,ih,pow_succ]

def family (n k : ℕ) (r : Rel (Space n)) : Prop :=
  ∃ w, Good k w ∧ r = allRuns n w

theorem fam_closed (n k : ℕ) : Closed (family n k) := by
  rintro _ _ ⟨w,hw,rfl⟩ ⟨v,hv,rfl⟩
  exact ⟨w++v, good_append hw hv,(combine n w v).symm⟩

/-- There is a quiet word having a diagonal factor for every mask. -/
theorem all_masks (s : Finset (Mask k)) :
    ∃ w, Quiet k w ∧ ∀ i ∈ s, ∃ u v, Quiet k u ∧ Quiet k v ∧
      w = (u ++ left i) ++ (right i ++ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[],quiet_nil k,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨w,h,g⟩ := ih
    refine ⟨(left x ++ right x) ++ w,quiet_append (diagonal x) h,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | m
    · exact ⟨[],w,quiet_nil k,h,by simp⟩
    · obtain ⟨u,v,hu,hv,e⟩ := g i m
      exact ⟨(left x ++ right x) ++ u,v,quiet_append (diagonal x) hu,hv,by simp [e]⟩

private theorem swap {x y : Mask k} (ne : x ≠ y) :
    (∃ i, x i = true ∧ y i = false) ∨ (∃ i, y i = true ∧ x i = false) := by
  by_contra! h
  apply ne
  funext i
  have a := h.1 i
  have b := h.2 i
  cases hx : x i <;> cases hy : y i <;> simp_all

private theorem actOfAppend {V : Type} (D : Machine V) (u v : Word) (x y : V) :
    (run D (u++v)).edge x y ↔ ∃ c, (run D u).edge x c ∧ (run D v).edge c y := by
  rw [join,step]

/-- At more than n² cut positions two paths repeat the same pair of states.
Splicing the prefix at one cut to the suffix at the other preserves both. -/
theorem splice (lt : n*n < 2^k) :
    ∃ z, (∀ y, ¬(act k z).edge .idle y) ∧ Two (family n k) (allRuns n z) := by
  classical
  obtain ⟨w,hw,split⟩ := all_masks (Finset.univ : Finset (Mask k))
  choose u v hu hv eq using (fun i => split i (Finset.mem_univ i))
  refine ⟨w ++ stop, reject hw, ?_⟩
  rintro ⟨M,a⟩ ⟨M',b⟩ ⟨N,c⟩ ⟨N',d⟩ ⟨mm,h⟩ ⟨nn,g⟩
  change M = M' at mm
  change N = N' at nn
  subst M'
  subst N'
  have cut (D : Machine (Fin n)) (p q : Fin n) (a : (run D (w ++ stop)).edge p q)
      (i : Mask k) : ∃ t, (run D (u i ++ left i)).edge p t ∧
        (run D (right i ++ v i ++ stop)).edge t q := by
    rw [eq i,List.append_assoc (u i ++ left i),join,step] at a
    exact a
  choose f hf lf using cut M a b h
  choose j hj lj using cut N c d g
  have swap_at (x y : Mask k) (e : f x = f y) (e' : j x = j y)
      (i : Fin k) (a' : x i = true) (b' : y i = false) :
      ∃ r, family n k r ∧ r.edge (M,a) (M,b) ∧ r.edge (N,c) (N,d) := by
    refine ⟨_,⟨_,replacement (hu x) (hv y) a' b',rfl⟩,⟨rfl,?_⟩,⟨rfl,?_⟩⟩
    · exact (actOfAppend M _ _ _ _).mpr ⟨f x,hf x,by rw [e]; exact lf y⟩
    · exact (actOfAppend N _ _ _ _).mpr ⟨j x,hj x,by rw [e']; exact lj y⟩
  have card : Fintype.card (Fin n × Fin n) < Fintype.card (Mask k) := by
    simp [Mask,lt]
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => (f x,j x)) card
  obtain ⟨a',b'⟩ := Prod.mk.inj e
  rcases swap ne with ⟨i,l,r⟩|⟨i,l,r⟩
  · exact swap_at x y a' b' i l r
  · exact swap_at y x a'.symm b'.symm i l r


end Gap
