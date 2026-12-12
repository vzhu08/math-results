module

public import Atoms.Blocks
public import Atoms.Decoder

@[expose] public section
namespace Atoms

variable {S R : Type} {p : Pair} {d : Delta S} {s : S}

structure Fixed (d : Delta S) (s : S) (p : Pair) : Prop where
  a : go d s p.a = s
  b : go d s p.b = s
  len : (out d s p.a).length = (out d s p.b).length

theorem Fixed.stays (f : Fixed d s p) {w} (h : Made p w) : go d s w = s := by
  induction h with
  | nil => rfl
  | left => exact f.a
  | right => exact f.b
  | app _ _ i j => rw [go_app,i,j]

theorem copies_add (w : Word) (i j : ℕ) :
    copies w (i+j) = copies w i ++ copies w j := by
  induction i with
  | zero => simp [copies]
  | succ i ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem Fixed.flat (f : Fixed d s p) (eq : out d s p.a = out d s p.b)
    {w} (h : Made p w) : ∃ n, out d s w = copies (out d s p.a) n := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | left => exact ⟨1,by simp [copies]⟩
  | right => exact ⟨1,by simp [copies,eq]⟩
  | app hu _ i j =>
    obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    exact ⟨a+b,by rw [out_app,f.stays hu,ha,hb,copies_add]⟩

theorem Fixed.decode (f : Fixed d s p) (ne : out d s p.a ≠ out d s p.b)
    (pos : 0 < (out d s p.a).length)
    {w} (h : Made p w) :
    let g := reader p.a p.b (out d s p.a) pos
    go g (emptyBuf pos) (out d s w) = emptyBuf pos ∧
    out g (emptyBuf pos) (out d s w) = w := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | left =>
    simpa only [ite_true] using
      read_chunk p.a p.b (out d s p.a) pos (out d s p.a) rfl
  | right =>
    simpa only [ite_eq_right (Ne.symm ne)] using
      read_chunk p.a p.b (out d s p.a) pos (out d s p.b) f.len.symm
  | app hu _ i j =>
    dsimp only at i j ⊢
    rw [out_app,f.stays hu,go_app,out_app,i.1,i.2,j.1,j.2]
    exact ⟨rfl,rfl⟩

private theorem periodic_of_blocks {a r : Word} {w : ℕ → Word} {y : Bits}
    (h : Cofinal (fun i => r ++ w i) y) (reps : ∀ i, ∃ n, w i = copies a n) :
    Periodic y := by
  have large (m : ℕ) : ∃ i n, m < n * a.length ∧ w i = copies a n := by
    obtain ⟨i,hi⟩ := h.2 (r.length+m+1)
    obtain ⟨n,hn⟩ := reps i
    simp only [hn,List.length_append,copies_length] at hi
    exact ⟨i,n,by omega,hn⟩
  obtain ⟨_,n,hn,_⟩ := large 0
  have pa : 0 < a.length := Nat.pos_of_mul_pos_left hn
  refine ⟨r,a,pa,fun m => ?_⟩
  obtain ⟨i,t,ht,eq⟩ := large (m * a.length)
  have lt : m < t := Nat.lt_of_mul_lt_mul_right ht
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt.le
  have g := h.1 i
  dsimp only at g
  rw [eq,hk,copies_add,← List.append_assoc] at g
  exact g.left

/-- An infinite transduct is ultimately periodic or admits a sequential inverse
on this stream. Prefixes can be hard-coded. -/
theorem Fixed.inverse [Finite S] (f : Fixed d s p)
    {v : ℕ → Word} {x y : Bits} {u r : Word}
    (blocks : ∀ i, Made p (v i)) (nz : ∀ i, 0 < (v i).length)
    (hx : Cofinal (fun i => u ++ v i) x)
    (hy : Cofinal (fun i => r ++ out d s (v i)) y) :
    Periodic y ∨ Maps y x := by
  by_cases e : out d s p.a = out d s p.b
  · exact .inl (periodic_of_blocks hy (fun i => f.flat e (blocks i)))
  have l := f.len
  have pos : 0 < (out d s p.a).length := by
    by_contra! h
    apply e
    rw [List.length_eq_zero_iff.mp (show (out d s p.a).length = 0 by omega),
        List.length_eq_zero_iff.mp (show (out d s p.b).length = 0 by omega)]
  let g := reader p.a p.b (out d s p.a) pos
  obtain ⟨M,hM⟩ := trim g (emptyBuf pos) u r
  right
  refine ⟨M,(hy.run M.2.2 M.2.1).mpr ?_⟩
  have eq (i : ℕ) : emit M (r ++ out d s (v i)) = u ++ v i := by
    have dec : out g (emptyBuf pos) (out d s (v i)) = v i := (f.decode e pos (blocks i)).2
    have hp : 0 < (out d s (v i)).length := by
      by_contra! hn
      have hi := nz i
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn),out] at dec
      rw [← dec] at hi
      exact Nat.lt_irrefl 0 hi
    rw [hM _ hp,dec]
  change Cofinal (fun i => emit M (r ++ out d s (v i))) x
  simp only [eq]
  exact hx

end Atoms
