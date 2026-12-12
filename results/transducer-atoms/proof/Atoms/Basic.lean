module

public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Atoms

abbrev Word := List Bool
abbrev Bits := ℕ → Bool
abbrev Delta (S : Type) := S → Bool → S × Word
abbrev Machine := Σ n : ℕ, Fin n × Delta (Fin n)

variable {S : Type}

def go (d : Delta S) (q : S) : Word → S
  | [] => q
  | a :: u => go d (d q a).1 u

def out (d : Delta S) (q : S) : Word → Word
  | [] => []
  | a :: u => (d q a).2 ++ out d (d q a).1 u

@[simp] theorem go_app (d : Delta S) (q : S) (u v : Word) :
    go d q (u++v) = go d (go d q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih _

theorem out_app (d : Delta S) (q : S) (u v : Word) :
    out d q (u++v) = out d q u ++ out d (go d q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, out, go, ih, List.append_assoc]

def emit (M : Machine) : Word → Word := out M.2.2 M.2.1

def Fits (w : Word) (x : Bits) := ∀ (i : ℕ) (hi : i < w.length), w[i] = x i

def Produces (f : Word → Word) (x y : Bits) :=
  (∀ w, Fits w x → Fits (f w) y) ∧
  ∀ k, ∃ w, Fits w x ∧ k ≤ (f w).length

def Maps (x y : Bits) := ∃ M : Machine, Produces (emit M) x y

def copies (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => w ++ copies w n

@[simp] theorem copies_length (w : Word) (n : ℕ) : (copies w n).length = n*w.length := by
  induction n <;> simp [copies, *, Nat.succ_mul, Nat.add_comm]

def Periodic (x : Bits) := ∃ u v : Word, 0 < v.length ∧ ∀ n, Fits (u ++ copies v n) x

def Minimal (x : Bits) := ∀ y, Maps x y → Periodic y ∨ Maps y x
def Atom (x : Bits) := ¬Periodic x ∧ Minimal x

theorem Fits.left {u v x} (h : Fits (u++v) x) : Fits u x := by
  intro i hi
  have g := h i (by simp; omega)
  rw [List.getElem_append_left hi] at g
  exact g

theorem Fits.shorter {u v x} (hu : Fits u x) (hv : Fits v x)
    (h : u.length ≤ v.length) : ∃ t, v = u ++ t := by
  refine ⟨v.drop u.length, ?_⟩
  have ht : v.take u.length = u := by
    apply List.ext_getElem
    · simp [h]
    · intro i a b
      rw [List.getElem_take,hv i (by omega),hu i b]
  simpa [ht] using (List.take_append_drop u.length v).symm

theorem Fits.eq {u v x} (hu : Fits u x) (hv : Fits v x) (h : u.length = v.length) :
    u = v := by
  apply List.ext_getElem h
  intro i a b
  rw [hu i a,hv i b]

def Cofinal (w : ℕ → Word) (x : Bits) := (∀ i, Fits (w i) x) ∧ ∀ k, ∃ i, k ≤ (w i).length

theorem Cofinal.unique {w x y} (h : Cofinal w x) (g : ∀ i, Fits (w i) y) : x = y := by
  funext k
  obtain ⟨i,hi⟩ := h.2 (k+1)
  exact (h.1 i k hi).symm.trans (g i k hi)

theorem Produces.unique {f x y z} (h : Produces f x y) (g : Produces f x z) : y = z := by
  funext k
  obtain ⟨w,hw,hl⟩ := h.2 (k+1)
  exact (h.1 w hw k hl).symm.trans (g.1 w hw k hl)

theorem Cofinal.run {w x y} (h : Cofinal w x) (d : Delta S) (s : S) :
    Produces (out d s) x y ↔ Cofinal (fun i => out d s (w i)) y := by
  constructor
  · intro a
    refine ⟨fun i => a.1 _ (h.1 i), fun k => ?_⟩
    obtain ⟨u,hu,hl⟩ := a.2 k
    obtain ⟨i,hi⟩ := h.2 u.length
    obtain ⟨v,hv⟩ := hu.shorter (h.1 i) hi
    exact ⟨i,by dsimp; rw [hv,out_app,List.length_append]; omega⟩
  · intro a
    constructor
    · intro u hu
      obtain ⟨i,hi⟩ := h.2 u.length
      obtain ⟨v,hv⟩ := hu.shorter (h.1 i) hi
      have g := a.1 i
      dsimp at g
      rw [hv,out_app] at g
      exact g.left
    · intro k
      obtain ⟨i,hi⟩ := a.2 k
      exact ⟨_,h.1 i,hi⟩

end Atoms
