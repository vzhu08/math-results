module

public import Gap.Splice
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

@[expose] public section
namespace Gap
open Binary

/-- An NFA with state set V, one initial state and an arbitrary accepting set. -/
def Separates {V : Type} (M : Machine V) (u v : Word) :=
  ∃ (x : V) (F : V → Prop), (∃ y, (run M u).edge x y ∧ F y) ∧
    ¬∃ y, (run M v).edge x y ∧ F y

variable {k n : ℕ}

private theorem idem {V : Type} {r : Rel V} (eq : r*r = r)
    {m : ℕ} (hm : 0 < m) : r^m = r := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · simp [h]
    rw [pow_succ,ih (by omega),eq]

private theorem good_many {w : Word} (h : Good k w) {m : ℕ} (hm : 0 < m) :
    Good k (many w m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · simpa [e,many] using h
    rw [many]
    exact good_append (ih (by omega)) h

private theorem bad_many {w : Word} (h : ∀ y, ¬(act k w).edge .idle y)
    {m : ℕ} (hm : 0 < m) : ∀ y, ¬(act k (many w m)).edge .idle y := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · simpa [e,many] using h
    rw [many]
    exact fun y a => by
      obtain ⟨z,g,_⟩ := (act_append _ _ _ _).mp a
      exact ih (by omega) z g

theorem binary_pair (lt : n*n < 2^k) :
    ∃ u v : Word, u.length = v.length ∧ Separates (autom k) u v ∧
      ∀ (M : Machine (Fin n)) (x y : Fin n), (run M v).edge x y → (run M u).edge x y := by
  classical
  obtain ⟨z,bad,interp⟩ := splice lt
  obtain ⟨a,ha⟩ := good_exists k
  have nonempty : ∃ r, family n k r := ⟨allRuns n a,a,ha,rfl⟩
  obtain ⟨e,⟨w,hw,rfl⟩,ee,m,hm,ff,sub⟩ :=
    absorb (fam_closed n k) nonempty interp
  let s := w ++ z ++ w
  have hs : ∀ y, ¬(act k s).edge .idle y := by
    intro y hy
    obtain ⟨b,hb,_⟩ := (act_append _ _ _ _).mp hy
    obtain ⟨c,hc,h⟩ := (act_append _ _ _ _).mp hb
    have := (hw.2 _).mp hc
    subst c
    exact bad b h
  have wl := hw.1
  have sl : 0 < s.length := by simp only [s,List.length_append]; omega
  let u := many w (m*s.length)
  let v := many s (m*w.length)
  have h1 := good_many hw (Nat.mul_pos hm sl)
  have h2 := bad_many hs (Nat.mul_pos hm wl)
  have eu : allRuns n u = allRuns n w := by
    dsimp only [u]
    rw [all_many,idem ee (Nat.mul_pos hm sl)]
  have ev : allRuns n v = (allRuns n w * allRuns n z * allRuns n w)^m := by
    dsimp only [v,s]
    rw [all_many,combine,combine,pow_mul,idem ff wl]
  refine ⟨u,v,?_,?_,?_⟩
  · dsimp only [u,v]
    rw [many_length,many_length]
    ring
  · refine ⟨.idle,fun y => y = .idle,⟨.idle,(h1.2 _).mpr rfl,rfl⟩,?_⟩
    rintro ⟨y,hy,_⟩
    exact h2 y hy
  · intro M x y h
    have a' : (allRuns n v).edge (M,x) (M,y) := ⟨rfl,h⟩
    rw [ev] at a'
    have b' : (allRuns n u).edge (M,x) (M,y) := by rw [eu]; exact sub _ _ a'
    exact b'.2

private def embed {V : Type} (M : Machine V) (e : V ↪ Fin n) :
    Machine (Fin n) := fun b => ⟨fun i j =>
      ∃ x y, i = e x ∧ j = e y ∧ (M b).edge x y⟩

private theorem simulate {V : Type} (M : Machine V) (e : V ↪ Fin n)
    (w : Word) (x y : V) :
    (run (embed M e) w).edge (e x) (e y) ↔ (run M w).edge x y := by
  induction w generalizing x with
  | nil => simp
  | cons b w ih =>
    rw [run,run,step,step]
    constructor
    · rintro ⟨i,⟨a,c,eq,rfl,h⟩,g⟩
      have := e.injective eq
      subst a
      exact ⟨c,h,(ih c).mp g⟩
    · rintro ⟨c,h,g⟩
      exact ⟨e c,⟨x,c,rfl,rfl,h⟩,(ih c).mpr g⟩

/-- Exponential orientation gap over two letters, for equal-length words. -/
theorem exponential (lt : n*n < 2^k) :
    ∃ (u v : Word) (V : Type) (inst : Fintype V) (M : Machine V),
      u.length = v.length ∧ u ≠ v ∧ @Fintype.card V inst = k+4 ∧ Separates M u v ∧
      ∀ (W : Type) [Fintype W], Fintype.card W ≤ n →
        ∀ N : Machine W, ¬Separates N v u := by
  obtain ⟨u,v,l,s,sub⟩ := binary_pair lt
  refine ⟨u,v,S k,inferInstance,autom k,l,?_,size k,s,?_⟩
  · rintro rfl
    obtain ⟨x,F,h,g⟩ := s
    exact g h
  · intro W inst h N sep
    let e : W ↪ Fin n := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb h)
    obtain ⟨x,F,⟨y,hxy,hy⟩,neg⟩ := sep
    exact neg ⟨y,(simulate N e u x y).mp
      (sub (embed N e) (e x) (e y) ((simulate N e v x y).mpr hxy)),hy⟩

end Gap
