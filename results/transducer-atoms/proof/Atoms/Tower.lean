module

public import Atoms.Inverse

@[expose] public section
namespace Atoms

def seg (T : ℕ → Pair) (z : Bits) (i : ℕ) : ℕ → Word
  | 0 => []
  | n+1 => seg T z i n ++ (T (i+n)).atBit (z (i+n))

variable (T : ℕ → Pair) (z : Bits)

theorem seg_bound (i n : ℕ) : n ≤ (seg T z i n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [seg,List.length_append,Pair.len_bit]
    have := (T (i+n)).pos
    omega

theorem seg_add (i n m : ℕ) :
    seg T z i (n+m) = seg T z i n ++ seg T z (i+n) m := by
  induction m with
  | zero => simp [seg]
  | succ m ih => rw [Nat.add_succ,seg,ih,seg,List.append_assoc,Nat.add_assoc i]

abbrev cut (n : ℕ) := seg T z 0 n

theorem cut_succ (n : ℕ) : cut T z (n+1) = cut T z n ++ (T n).atBit (z n) := by
  simp only [cut,seg,zero_add]

theorem extend_cut {n m : ℕ} (h : n ≤ m) : ∃ v, cut T z m = cut T z n ++ v := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_,seg_add T z 0 n i⟩

def encode : Bits := fun n => (cut T z (n+1))[n]'(seg_bound T z 0 (n+1))

theorem fits_cut (n : ℕ) : Fits (cut T z n) (encode T z) := by
  intro i hi
  let m := max n (i+1)
  obtain ⟨u,hu⟩ := extend_cut T z (show n ≤ m from le_max_left _ _)
  obtain ⟨v,hv⟩ := extend_cut T z (show i+1 ≤ m from le_max_right _ _)
  have f : i < (cut T z m).length := by rw [hu,List.length_append]; omega
  have hb : i < (cut T z (i+1)).length := seg_bound T z 0 (i+1)
  change _ = (cut T z (i+1))[i]'hb
  trans (cut T z m)[i]
  · simp only [hu,List.getElem_append_left hi]
  · simp only [hv,List.getElem_append_left hb]

theorem encode_injective : Function.Injective (encode T) := by
  intro y z eq
  have lens (n : ℕ) : (cut T y n).length = (cut T z n).length := by
    induction n with
    | zero => rfl
    | succ n ih => rw [cut_succ,cut_succ,List.length_append,List.length_append,
        Pair.len_bit,Pair.len_bit,ih]
  have same (n : ℕ) : cut T y n = cut T z n := by
    have g := fits_cut T y n
    rw [eq] at g
    exact g.eq (fits_cut T z n) (lens n)
  funext n
  have h := same (n+1)
  rw [cut_succ,cut_succ,same n] at h
  have g := List.append_cancel_left h
  cases hy : y n <;> cases hz : z n <;> simp_all only [Pair.atBit,Bool.false_eq_true,
    ite_false,ite_true,Pair.ne,Ne.symm (T n).ne]

theorem below (r : ∀ k, Refines (T k) (T (k+1))) (n i : ℕ) :
    Refines (T n) (T (n+i)) := by
  induction i with
  | zero => exact ⟨.left,.right⟩
  | succ i ih => exact ⟨(r (n+i)).1.trans ih,(r (n+i)).2.trans ih⟩

theorem makes (r : ∀ k, Refines (T k) (T (k+1))) (j n : ℕ) :
    Made (T j) (seg T z (j+1) n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [seg]
    apply Made.app ih
    have h := below T r j (1+n)
    rw [← Nat.add_assoc] at h
    unfold Pair.atBit
    split
    · exact h.2
    · exact h.1

theorem handle (r : ∀ k, Refines (T k) (T (k+1))) (j : ℕ) (M : Machine)
    (bal : Balanced M.2.2 (T j)) {y : Bits} (h : Produces (emit M) (encode T z) y) :
    Periodic y ∨ Maps y (encode T z) := by
  let d := M.2.2
  let q := M.2.1
  let u := cut T z (j+1)
  let s := go d q u
  let v := fun i => seg T z (j+1) (i+1)
  have hx : Cofinal (fun i => u ++ v i) (encode T z) := by
    have eq (i : ℕ) : cut T z (j+1+(i+1)) = u ++ v i := by
      simpa only [cut,zero_add] using seg_add T z 0 (j+1) (i+1)
    constructor
    · intro i
      dsimp only
      rw [← eq]
      exact fits_cut T z _
    · intro k
      refine ⟨k,?_⟩
      dsimp only
      rw [← eq]
      exact le_trans (by omega : k ≤ j+1+(k+1)) (seg_bound T z 0 _)
  have hy := (hx.run d q).mp h
  simp only [out_app] at hy
  have fixed : Fixed d s (T j) := by
    have b := bal (go d q (cut T z j))
    dsimp only at b
    unfold s u
    rw [cut_succ,go_app]
    change Fixed M.2.2 (go M.2.2 (go d q (cut T z j)) _) _
    unfold Pair.atBit
    split
    · rw [b.1]
      exact ⟨b.2.1,b.2.2.1,b.2.2.2⟩
    · exact ⟨b.2.1,b.2.2.1,b.2.2.2⟩
  exact fixed.inverse (v := v) (fun i => makes T z r j (i+1))
    (fun i => lt_of_lt_of_le (Nat.zero_lt_succ i) (seg_bound T z (j+1) _)) hx hy


/-- A copy of all binary sequences in which every infinite nonperiodic
transduct lets a sequential machine reconstruct the original stream. -/
theorem family : ∃ f : Bits → Bits, Function.Injective f ∧ ∀ z, Minimal (f z) := by
  let : Nonempty Machine := ⟨⟨1,0,fun q _ => (q,[])⟩⟩
  obtain ⟨m,hm⟩ := exists_surjective_nat Machine
  let next (i : ℕ) (p : Pair) := (refine_pair (m i).2.2 p).choose
  let T : ℕ → Pair := Nat.rec ⟨[false],[true],rfl,by decide⟩ next
  have h (i : ℕ) : Refines (T i) (T (i+1)) ∧ Balanced (m i).2.2 (T (i+1)) :=
    (refine_pair (m i).2.2 (T i)).choose_spec
  refine ⟨encode T,encode_injective T,?_⟩
  rintro z y ⟨M,hM⟩
  obtain ⟨i,rfl⟩ := hm M
  exact handle T z (fun k => (h k).1) (i+1) (m i) (h i).2 hM

end Atoms
