module

public import Gap.Absorb
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace Gap

abbrev Word := List Bool
abbrev Machine (V : Type) := Bool → Rel V

variable {V : Type}

def run (D : Machine V) : Word → Rel V
  | [] => 1
  | b::w => D b * run D w

@[simp] theorem nil_edge (D : Machine V) (x y : V) :
    (run D []).edge x y ↔ x = y := Iff.rfl

theorem join (D : Machine V) (u v : Word) :
    run D (u++v) = run D u * run D v := by
  induction u with
  | nil => simp [run]
  | cons b u ih => simp [run,ih,mul_assoc]

@[simp] theorem singleton (D : Machine V) (b : Bool) : run D [b] = D b := by
  simp [run]

def many (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => many w n ++ w

theorem many_length (w : Word) (n : ℕ) : (many w n).length = n*w.length := by
  induction n with
  | zero => simp [many]
  | succ n ih => simp [many,ih,Nat.succ_mul]

theorem many_run (D : Machine V) (w : Word) (n : ℕ) :
    run D (many w n) = (run D w)^n := by
  induction n with
  | zero => simp [many,run]
  | succ n ih => rw [many,join,ih,pow_succ]

/-- The actual binary nondeterministic automaton with k+4 states. -/
inductive S (k : ℕ)
  | idle | wait | hit | done | clock (i : Fin k)
deriving Fintype, DecidableEq

namespace Binary
open S
variable {k : ℕ}

theorem size (k : ℕ) : Fintype.card (S k) = k+4 := by
  let e : S k ≃ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin k :=
    { toFun := fun
        | idle => .inl ()
        | wait => .inr (.inl ())
        | hit => .inr (.inr (.inl ()))
        | done => .inr (.inr (.inr (.inl ())))
        | clock i => .inr (.inr (.inr (.inr i)))
      invFun := fun
        | .inl _ => idle
        | .inr (.inl _) => wait
        | .inr (.inr (.inl _)) => hit
        | .inr (.inr (.inr (.inl _))) => done
        | .inr (.inr (.inr (.inr i))) => clock i
      left_inv := by intro a; cases a <;> rfl
      right_inv := by rintro (_|_|_|_|_) <;> rfl }
  rw [Fintype.card_congr e]
  simp
  omega

def autom (k : ℕ) : Machine (S k) := fun b => ⟨fun x y =>
  match x, b with
  | idle, false => y = idle
  | idle, true => y = wait
  | hit, false => y = hit
  | hit, true => y = done
  | done, false => y = hit
  | done, true => y = idle
  | wait, true => False
  | wait, false => y = idle ∨ ∃ i : Fin k, i.val + 1 = k ∧ y = clock i
  | clock i, true => y = clock i ∨ i.val = 0 ∧ y = hit
  | clock i, false => ∃ j : Fin k, i.val = j.val + 1 ∧ y = clock j⟩

def code (b : Bool) : Word := if b then [true,false] else [false]

def data (xs : Word) := xs.flatMap code

abbrev act (k : ℕ) := run (autom k)

theorem next_hit (b : Bool) (y : S k) :
    (act k (code b)).edge hit y ↔ y = hit := by
  cases b <;> simp [act,code,run,step,autom]

theorem next_idle (b : Bool) (y : S k) :
    (act k (code b)).edge idle y ↔
    y = idle ∨ b = true ∧ ∃ i : Fin k, i.val+1 = k ∧ y = clock i := by
  cases b <;> simp [act,code,run,step,autom]

theorem next_clock (b : Bool) (i : Fin k) (y : S k) :
    (act k (code b)).edge (clock i) y ↔
    (∃ j : Fin k, i.val = j.val+1 ∧ y = clock j) ∨
      i.val = 0 ∧ b = true ∧ y = hit := by
  cases b <;> simp [act,code,run,step,autom,or_and_right,exists_or, and_assoc]

theorem hit_data (xs : Word) (y : S k) :
    (act k (data xs)).edge hit y ↔ y = hit := by
  induction xs with
  | nil => simp [data,act,eq_comm]
  | cons b xs ih =>
    change (run (autom k) (code b ++ data xs)).edge _ _ ↔ _
    rw [join,step]
    simp only [← show act k = run (autom k) from rfl, next_hit]
    simpa using ih

theorem clock_data (xs : Word) (i : Fin k) (y : S k) :
    (act k (data xs)).edge (clock i) y ↔
    (∃ j : Fin k, i.val = j.val + xs.length ∧ y = clock j) ∨
      xs[i.val]? = some true ∧ y = hit := by
  induction xs generalizing i with
  | nil => simp [data,act,Fin.val_inj,eq_comm]
  | cons b xs ih =>
    change (run (autom k) (code b ++ data xs)).edge _ _ ↔ _
    rw [join,step]
    change (∃ z, (act k (code b)).edge (clock i) z ∧ (act k (data xs)).edge z y) ↔ _
    simp only [next_clock, List.length_cons]
    constructor
    · rintro ⟨z,(⟨j,ij,rfl⟩|⟨hi,hb,rfl⟩),hz⟩
      · rcases (ih j).mp hz with ⟨l,hl,rfl⟩|⟨h,hy⟩
        · exact Or.inl ⟨l,by omega,rfl⟩
        · exact Or.inr ⟨by rw [ij,List.getElem?_cons_succ,h],hy⟩
      · exact Or.inr ⟨by rw [hi,List.getElem?_cons_zero,hb],(hit_data xs y).mp hz⟩
    · rintro (⟨l,hl,rfl⟩|⟨h,hy⟩)
      · let j : Fin k := ⟨i.val-1,by omega⟩
        have ej : j.val = i.val-1 := rfl
        exact ⟨clock j,Or.inl ⟨j,by omega,rfl⟩,(ih j).mpr (Or.inl ⟨l,by omega,rfl⟩)⟩
      · by_cases hi : i.val = 0
        · simp [hi] at h
          exact ⟨hit,Or.inr ⟨hi,h,rfl⟩,(hit_data xs _).mpr hy⟩
        · let j : Fin k := ⟨i.val-1,by omega⟩
          have ej : i.val = j.val+1 := by dsimp [j]; omega
          rw [ej,List.getElem?_cons_succ] at h
          exact ⟨clock j,Or.inl ⟨j,ej,rfl⟩,(ih j).mpr (Or.inr ⟨h,hy⟩)⟩

theorem idle_data (xs : Word) (y : S k) (lk : xs.length ≤ k) :
    (act k (data xs)).edge idle y ↔
    y = idle ∨ ∃ (i : ℕ) (j : Fin k),
      xs[i]? = some true ∧ j.val + xs.length = k+i ∧ y = clock j := by
  induction xs with
  | nil => simp [data,act,eq_comm]
  | cons b xs ih =>
    change (run (autom k) (code b ++ data xs)).edge _ _ ↔ _
    rw [join,step]
    change (∃ z, (act k (code b)).edge idle z ∧ (act k (data xs)).edge z y) ↔ _
    simp only [next_idle,List.length_cons] at *
    specialize ih (by omega)
    constructor
    · rintro ⟨z,(rfl|⟨hb,j,hj,rfl⟩),hz⟩
      · rcases ih.mp hz with h|⟨i,l,hi,hl,hy⟩
        · exact Or.inl h
        · exact Or.inr ⟨i+1,l,by simpa using hi,by omega,hy⟩
      · rcases (clock_data xs j y).mp hz with ⟨l,hl,hy⟩|⟨f,_⟩
        · exact Or.inr ⟨0,l,by simp [hb],by omega,hy⟩
        · rw [List.getElem?_eq_none (by omega)] at f
          contradiction
    · rintro (hy|⟨i,j,hi,hj,hy⟩)
      · exact ⟨idle,Or.inl rfl,ih.mpr (Or.inl hy)⟩
      · cases i with
        | zero =>
          simp at hi
          let z : Fin k := ⟨k-1,by omega⟩
          have ez : z.val+1 = k := by dsimp [z]; omega
          exact ⟨clock z,Or.inr ⟨hi,z,ez,rfl⟩,
            (clock_data xs z y).mpr (Or.inl ⟨j,by omega,hy⟩)⟩
        | succ i =>
          exact ⟨idle,Or.inl rfl,ih.mpr (Or.inr ⟨i,j,by simpa using hi,by omega,hy⟩)⟩

end Binary
end Gap
