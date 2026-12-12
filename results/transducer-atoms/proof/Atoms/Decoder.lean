module

public import Atoms.Basic
public import Mathlib.Data.Set.Finite.List

@[expose] public section
namespace Atoms

variable {S : Type}

theorem realize [Finite S] (d : Delta S) (s : S) : ∃ M, emit M = out d s := by
  let := Fintype.ofFinite S
  let n := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let f : Delta (Fin n) := fun q b => (e (d (e.symm q) b).1,(d (e.symm q) b).2)
  refine ⟨⟨n,e s,f⟩,?_⟩
  change out f (e s) = out d s
  funext w
  induction w generalizing s with
  | nil => rfl
  | cons a u ih => simp only [out,f,e.symm_apply_apply,ih]

/-- Skip an arbitrary fixed prefix on input and prepend another on output. -/
theorem trim [Finite S] (d : Delta S) (s : S) (p r : Word) :
    ∃ M : Machine, ∀ w : Word, 0 < w.length → emit M (r++w) = p ++ out d s w := by
  induction r with
  | nil =>
    let lift (t : S × Word) : Option S × Word := (some t.1,t.2)
    let u : Delta (Option S) := fun q b => match q with
      | none => (some (d s b).1,p ++ (d s b).2)
      | some x => lift (d x b)
    have aux (x : S) (w : Word) : out u (some x) w = out d x w := by
      induction w generalizing x with
      | nil => rfl
      | cons b w ih => simp only [out,u,lift,ih]
    obtain ⟨M,h⟩ := realize u none
    refine ⟨M,?_⟩
    intro w hw
    cases w with
    | nil => simp at hw
    | cons a v => simp only [List.nil_append,h,out,u,aux,List.append_assoc]
  | cons a r ih =>
    obtain ⟨M,h⟩ := ih
    let f : Delta (Option (Fin M.1)) := fun q b => match q with
      | none => (some M.2.1,[])
      | some x => (some (M.2.2 x b).1, (M.2.2 x b).2)
    have g (x : Fin M.1) (w : Word) : out f (some x) w = out M.2.2 x w := by
      induction w generalizing x with
      | nil => rfl
      | cons b w ih => simp only [out,f,ih]
    obtain ⟨N,e⟩ := realize f none
    refine ⟨N,fun w hw => ?_⟩
    rw [e,List.cons_append,out]
    change [] ++ out f (some M.2.1) (r++w) = _
    rw [List.nil_append,g]
    exact h w hw

def Buf (n : ℕ) := {w : Word // w.length < n}

instance (n : ℕ) : Finite (Buf n) := (List.finite_length_lt Bool n).to_subtype

def emptyBuf {n : ℕ} (h : 0 < n) : Buf n := ⟨[],h⟩

def reader (a b p : Word) (h : 0 < p.length) : Delta (Buf p.length) := fun q x =>
  let t := q.val ++ [x]
  if h' : t.length < p.length then (⟨t,h'⟩,[])
  else (emptyBuf h,if t = p then a else b)

theorem read_chunk (a b p : Word) (h : 0 < p.length) (v : Word) (hv : v.length = p.length) :
    go (reader a b p h) (emptyBuf h) v = emptyBuf h ∧
    out (reader a b p h) (emptyBuf h) v = (if v = p then a else b) := by
  let d := reader a b p h
  suffices ∀ (w : Word) (q : Buf p.length), q.val.length + w.length = p.length →
      go d q w = emptyBuf h ∧ out d q w = (if q.val ++ w = p then a else b) by
    exact this v (emptyBuf h) (by simp [emptyBuf,hv])
  intro w
  induction w with
  | nil =>
    intro q hl
    have hq := q.property
    simp at hl
    omega
  | cons x w ih =>
    intro q hl
    have hq := q.property
    cases w with
    | nil =>
      have hn : ¬(q.val ++ [x]).length < p.length := by simp at hl ⊢; omega
      simp only [go,out,d,reader,dite_eq_right hn,List.append_nil,and_self]
    | cons y w =>
      have hm : (q.val ++ [x]).length < p.length := by simp at hl ⊢; omega
      have ht := ih (q := ⟨q.val ++ [x],hm⟩) (by simp at hl ⊢; omega)
      simpa only [go,out,d,reader,dite_eq_left hm,List.nil_append,List.append_assoc,
        List.singleton_append] using ht

end Atoms
