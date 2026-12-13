module

public import Gap.Binary

@[expose] public section
namespace Gap.Binary
open S

variable {k : ℕ}

abbrev Mask (k : ℕ) := Fin k → Bool

def left (x : Mask k) := data (List.ofFn x)
def flush (k : ℕ) := left (k := k) (fun _ => false)
def right (x : Mask k) := left (fun i => !(x i)) ++ flush k

theorem left_idle (x : Mask k) (y : S k) :
    (act k (left x)).edge idle y ↔
    y = idle ∨ ∃ j : Fin k, x j = true ∧ y = clock j := by
  rw [left,idle_data _ _ (by simp)]
  simp only [List.length_ofFn, List.getElem?_ofFn]
  apply or_congr_right
  constructor
  · rintro ⟨i,j,h,e,rfl⟩
    have eq : i = j.val := by omega
    subst i
    exact ⟨j,by simpa using h,rfl⟩
  · rintro ⟨j,h,rfl⟩
    exact ⟨j.val,j,by simp [h],by omega,rfl⟩

theorem left_clock (x : Mask k) (i : Fin k) (y : S k) :
    (act k (left x)).edge (clock i) y ↔ x i = true ∧ y = hit := by
  rw [left,clock_data]
  simp only [List.length_ofFn,List.getElem?_ofFn,dite_eq_left i.isLt,Fin.eta,Option.some.injEq]
  exact or_iff_right (by rintro ⟨j,e,_⟩; omega)

theorem left_hit (x : Mask k) (y : S k) :
    (act k (left x)).edge hit y ↔ y = hit := hit_data _ _

theorem act_append (u v : Word) (a b : S k) :
    (act k (u++v)).edge a b ↔ ∃ c, (act k u).edge a c ∧ (act k v).edge c b := by
  rw [act,join,step]

theorem right_idle (x : Mask k) (y : S k) :
    (act k (right x)).edge idle y ↔ y = idle := by
  rw [right,flush,act_append]
  constructor
  · rintro ⟨z,h,g⟩
    rcases (left_idle _ _).mp h with rfl|⟨i,_,rfl⟩
    · simpa [left_idle] using g
    · simp [left_clock] at g
  · intro h
    exact ⟨idle,(left_idle _ _).mpr (.inl rfl),(left_idle _ _).mpr (.inl h)⟩

theorem right_clock (x : Mask k) (i : Fin k) (y : S k) :
    (act k (right x)).edge (clock i) y ↔ x i = false ∧ y = hit := by
  rw [right,flush,act_append]
  simp [left_clock, left_hit, and_assoc]

theorem right_hit (x : Mask k) (y : S k) :
    (act k (right x)).edge hit y ↔ y = hit := by
  rw [right,flush,act_append]
  simp [left_hit]

def Quiet (k : ℕ) (w : Word) :=
  (∀ y, (act k w).edge idle y ↔ y = idle) ∧ (∀ y, (act k w).edge hit y ↔ y = hit)

theorem diagonal (x : Mask k) : Quiet k (left x ++ right x) := by
  constructor
  · intro y
    rw [act_append]
    constructor
    · rintro ⟨z,h,g⟩
      rcases (left_idle x z).mp h with rfl|⟨i,hx,rfl⟩
      · exact (right_idle x _).mp g
      · simp [right_clock,hx] at g
    · intro h
      exact ⟨idle,(left_idle x _).mpr (.inl rfl),(right_idle x _).mpr h⟩
  · intro y
    simp [act_append,left_hit,right_hit]

theorem cross {x y : Mask k} {i : Fin k} (a : x i = true) (b : y i = false) :
    (act k (left x ++ right y)).edge idle hit := by
  exact (act_append _ _ _ _).mpr
    ⟨clock i,(left_idle _ _).mpr (.inr ⟨i,a,rfl⟩),(right_clock _ i _).mpr ⟨b,rfl⟩⟩

theorem quiet_append {u v} (a : Quiet k u) (b : Quiet k v) : Quiet k (u++v) := by
  constructor
  · intro y
    simp [act_append,a.1,b.1]
  · intro y
    simp [act_append,a.2,b.2]

theorem quiet_nil (k : ℕ) : Quiet k [] := by simp [Quiet,act,eq_comm]

def stop : Word := [true,true]

theorem idle_stop (y : S k) : ¬(act k stop).edge idle y := by
  simp [act,stop,run,step,autom]

theorem hit_stop (y : S k) : (act k stop).edge hit y ↔ y = idle := by
  simp [act,stop,run,step,autom]

def Good (k : ℕ) (w : Word) :=
  0 < w.length ∧ ∀ y, (act k w).edge idle y ↔ y = idle

theorem good_append {u v} (a : Good k u) (b : Good k v) : Good k (u++v) := by
  refine ⟨by rw [List.length_append]; have := a.1; omega,?_⟩
  intro y
  simp [act_append,a.2,b.2]

theorem replacement {x y : Mask k} {i : Fin k} {u v : Word}
    (a : Quiet k u) (b : Quiet k v) (hx : x i = true) (hy : y i = false) :
    Good k ((u ++ left x) ++ (right y ++ v ++ stop)) := by
  refine ⟨by simp [stop],?_⟩
  intro t
  rw [List.append_assoc u, ← List.append_assoc (left x), ← List.append_assoc (left x)]
  simp only [act_append,a.1,exists_eq_left]
  constructor
  · rintro ⟨l,⟨j,⟨s,hs,hg⟩,hj⟩,hl⟩
    rcases (left_idle x _).mp hs with rfl|⟨z,_,rfl⟩
    · have := (right_idle y _).mp hg
      subst j
      have := (b.1 _).mp hj
      subst l
      exact False.elim (idle_stop _ hl)
    · have := ((right_clock y z _).mp hg).2
      subst j
      have := (b.2 _).mp hj
      subst l
      exact (hit_stop _).mp hl
  · intro e
    exact ⟨hit,⟨hit,(act_append _ _ _ _).mp (cross hx hy),(b.2 _).mpr rfl⟩,
      (hit_stop _).mpr e⟩

theorem good_exists (k : ℕ) : ∃ w, Good k w := by
  refine ⟨[false],by simp,?_⟩
  intro y
  simp [act,autom]

theorem reject {w} (h : Quiet k w) (y : S k) : ¬(act k (w++stop)).edge idle y := by
  simp [act_append,h.1,idle_stop]

end Gap.Binary
