import AstraLive.Edge
import AstraLive.Walks
noncomputable section
open scoped Classical
open CircuitPorts PortSpectrum
namespace PortLink

variable {V P : Type} [Fintype V] [Fintype P] {r : ℕ}

/-- The surviving incoming ports and their other ends. -/
def color (e : Pairing (Port V r)) (f : P ↪ Port V r) (l : List P) (x : Port V r) :=
  decide (∃ p ∈ l, f p = x ∨ e.mate (f p) = x)

def site (f : P ↪ Port V r) (p : P) := (f p).1

theorem next_in_word {Q : Type} {R : Q → Q → Prop} (a : Q) (l : List Q)
    (hc : List.IsChain R (a :: (l ++ [a]))) (p : Q) (hp : p ∈ a :: l) :
    ∃ y ∈ a :: l, R p y := by
  have aux (x : Q) (t : List Q)
      (ht : List.IsChain R (x :: (t ++ [a]))) (hm : p ∈ x :: t) :
      ∃ y ∈ t ++ [a], R p y := by
    induction t generalizing x with
    | nil =>
        have hpx : p = x := by simpa using hm
        subst x
        change List.IsChain R [p, a] at ht
        exact ⟨a, by simp, (List.isChain_cons_cons.mp ht).1⟩
    | cons b t ih =>
        change List.IsChain R (x :: b :: (t ++ [a])) at ht
        obtain ⟨hxb, hb⟩ := List.isChain_cons_cons.mp ht
        rcases List.mem_cons.mp hm with hpx | hmem
        · subst x
          exact ⟨b, by simp, hxb⟩
        · obtain ⟨y, hy, hpy⟩ := ih b hb hmem
          exact ⟨y, List.mem_cons.mpr (Or.inr hy), hpy⟩
  obtain ⟨y, hy, hpy⟩ := aux a l hc hp
  refine ⟨y, ?_, hpy⟩
  simpa [or_comm] using hy

omit [Fintype V] [Fintype P] in
theorem used (e : Pairing (Port V r)) (f : P ↪ Port V r) (l : List P) (x : Port V r) :
    color e f l x = true ↔ ∃ p ∈ l, f p = x ∨ e.mate (f p) = x := decide_eq_true_iff

omit [Fintype V] [Fintype P] in
theorem mate_eq (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p)) (p : P) :
    f (g.symm p) = e.mate (f p) := by
  apply e.inv.injective
  rw [← hg,g.apply_symm_apply,e.inv]

omit [Fintype V] [Fintype P] in
private theorem co_site (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    {p y : P} (h : follows (site f) g p y) :
    (e.mate (f y)).1 = (f p).1 ∧ e.mate (f y) ≠ f p := by
  rw [← mate_eq e f g hg]
  exact ⟨h.1, f.injective.ne h.2⟩

omit [Fintype V] [Fintype P] in
private theorem active_pair (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (l : List P) (h : closed (site f) g l) (hs : (l.map (site f)).Nodup) :
    (∀ p ∈ l, ∃ y ∈ l, follows (site f) g p y) ∧
    (∀ p ∈ l, ∀ y ∈ l, follows (site f) g p y →
      ∀ x : Port V r, x.1 = (f p).1 →
        (color e f l x = true ↔ x = f p ∨ x = e.mate (f y))) ∧
    ∀ p ∈ l, (e.mate (f p)).1 ∈ (l.map (site f)).toFinset := by
  have suc : ∀ p ∈ l, ∃ y ∈ l, follows (site f) g p y := by
    cases l with
    | nil => exact False.elim h
    | cons a t => exact next_in_word a t h
  let out (p) := (e.mate (f p)).1
  have him : (l.map (site f)).toFinset = l.toFinset.image out := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      obtain ⟨y,hy,hy'⟩ := suc p hp
      exact Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,(co_site e f g hg hy').1⟩
    · refine Finset.card_image_le.trans ?_
      rw [List.toFinset_card_of_nodup hs, List.length_map,
        List.toFinset_card_of_nodup (List.Nodup.of_map _ hs)]
  have oi : Set.InjOn out ↑l.toFinset := Finset.card_image_iff.mp (by
    rw [← him,List.toFinset_card_of_nodup hs, List.length_map,
      List.toFinset_card_of_nodup (List.Nodup.of_map _ hs)])
  refine ⟨suc,?_,?_⟩
  · intro p hp y hy hy' x hx
    rw [used]
    constructor
    · rintro ⟨a,ha,rfl|rfl⟩
      · left
        exact congrArg f (List.inj_on_of_nodup_map hs ha hp hx)
      · right
        have hya : a = y := oi (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hy)
          (hx.trans (co_site e f g hg hy').1.symm)
        rw [hya]
    · rintro (rfl|rfl)
      · exact ⟨p,hp,Or.inl rfl⟩
      · exact ⟨y,hy,Or.inr rfl⟩
  · intro p hp
    rw [him]
    exact Finset.mem_image.mpr ⟨p,List.mem_toFinset.mpr hp,rfl⟩

omit [Fintype P] in
theorem word_single (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (l : List P) (h : closed (site f) g l) (hs : (l.map (site f)).Nodup) :
    Single e (color e f l) ∧ verts (color e f l) = (l.map (site f)).toFinset ∧
      (verts (color e f l)).card = l.length := by
  obtain ⟨suc,both,back⟩ := active_pair e f g hg l h hs
  have ver : verts (color e f l) = (l.map (site f)).toFinset := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨p,hp,he|he⟩ := (used _ _ _ _).mp hj
      · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,congrArg Prod.fst he⟩)
      · have t := back p hp
        rw [he] at t
        exact t
    · intro hi
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(f p).2,
        (used _ _ _ _).mpr ⟨p,hp,Or.inl rfl⟩⟩
  refine ⟨?_,ver,by rw [ver,List.toFinset_card_of_nodup hs,List.length_map]⟩
  have ec : EdgeColor e (color e f l) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [used,used]
    constructor
    · rintro ⟨p,hp,hp'|hp'⟩
      · exact ⟨p,hp,Or.inr (by rw [hp',e.inv])⟩
      · exact ⟨p,hp,Or.inl (e.inv.injective hp')⟩
    · rintro ⟨p,hp,rfl|rfl⟩
      · exact ⟨p,hp,Or.inr rfl⟩
      · exact ⟨p,hp,Or.inl (e.inv _).symm⟩
  refine ⟨⟨ec,?_⟩,?_,?_⟩
  · intro i
    by_cases hi : i ∈ verts (color e f l)
    · rw [ver] at hi
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      obtain ⟨y,hy,hpy⟩ := suc p hp
      obtain ⟨h1,h2⟩ := co_site e f g hg hpy
      right
      refine ⟨(f p).2,(e.mate (f y)).2,fun he => h2 (Prod.ext h1 he.symm),?_⟩
      intro j
      rw [both p hp y hy hpy (site f p,j) rfl]
      simp [Prod.ext_iff,site,h1]
    · left
      intro j
      by_contra! hj
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,by simpa using hj⟩)
  · cases l with
    | nil => exact False.elim h
    | cons a l => exact ⟨f a,(used _ _ _ _).mpr ⟨a,by simp,Or.inl rfl⟩⟩
  · rintro d hd hle ⟨x,hx⟩
    have same (p y : P) (hp : p ∈ l) (hy : y ∈ l) (hpy : follows (site f) g p y) :
        d (f p) = d (f y) := by
      rw [← hd.1 (f y)]
      obtain ⟨h1,h2⟩ := co_site e f g hg hpy
      rcases hd.2 (f p).1 with hz|⟨i,j,hij,hij'⟩
      · exact (hz (f p).2).trans (by rw [← h1] at hz; exact (hz _).symm)
      · have split (k) (hk : k = i ∨ k = j) :=
          (both p hp y hy hpy ((f p).1,k) rfl).mp
            (Bool.le_iff_imp.mp (hle _) ((hij' k).mpr hk))
        have si := split i (Or.inl rfl)
        have sj := split j (Or.inr rfl)
        have hne : ((f p).1,i) ≠ ((f p).1,j) := fun he => hij (congrArg Prod.snd he)
        have hi : d ((f p).1,i) = true := (hij' i).mpr (Or.inl rfl)
        have hj : d ((f p).1,j) = true := (hij' j).mpr (Or.inr rfl)
        rcases si with si|si <;> rcases sj with sj|sj
        · exact (hne (si.trans sj.symm)).elim
        · rw [← si,← sj,hi,hj]
        · rw [← sj,← si,hi,hj]
        · exact (hne (si.trans sj.symm)).elim
    have eq (p y : P) (hp : p ∈ l) (hy : y ∈ l) : d (f p) = d (f y) := by
      cases l with
      | nil => simp at hp
      | cons a t =>
        have hh : List.IsChain (follows (site f) g) ((a::t) ++ [a]) := h
        have ch := hh.left_of_append.imp_of_mem_imp same
        have ha (j) (hj : j ∈ a::t) : d (f a) = d (f j) := by
          rcases List.mem_cons.mp hj with rfl|hj
          · rfl
          · exact List.IsChain.cons_induction (fun b => d (f a) = d (f b)) t ch
              (fun _ _ h₁ h₂ => h₂.trans h₁) rfl _ hj
        exact (ha p hp).symm.trans (ha y hy)
    obtain ⟨p,hp,he⟩ := (used _ _ _ x).mp (Bool.le_iff_imp.mp (hle x) hx)
    have hdp : d (f p) = true := by
      rcases he with he | he
      · rwa [he]
      · rwa [← hd.1 (f p),he]
    apply le_antisymm hle
    intro u
    apply Bool.le_iff_imp.mpr
    intro hu
    obtain ⟨y,hy,rfl|rfl⟩ := (used _ _ _ u).mp hu
    · exact (eq y p hy hp).trans hdp
    · rw [hd.1,eq y p hy hp,hdp]
omit [Fintype V] [Fintype P] in
theorem seam (v : P → V) (g : Equiv.Perm P) (l : List P)
    (h : closed v g l) : ∃ p ∈ l, l.getLast? = some p ∧ List.IsChain (follows v g) (p::l) := by
  cases l with
  | nil => exact False.elim h
  | cons a t =>
    have hh : List.IsChain (follows v g) ((a::t) ++ [a]) := h
    let p := (a::t).getLast (by simp)
    have hp : (a::t).getLast? = some p := List.getLast?_eq_some_getLast _
    exact ⟨p,List.getLast_mem _,hp,List.isChain_cons_cons.mpr
      ⟨(List.isChain_append.mp hh).2.2 p hp a rfl,hh.left_of_append⟩⟩

omit [Fintype P] in
theorem word_unique (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (l m : List P) (h : closed (site f) g l) (hs : (l.map (site f)).Nodup)
    (h' : closed (site f) g m) (hs' : (m.map (site f)).Nodup)
    (he : color e f l = color e f m) (hy : l.getLast? = m.getLast?) :
    l = m := by
  have len : l.length = m.length := by
    rw [← (word_single e f g hg l h hs).2.2, he, (word_single e f g hg m h' hs').2.2]
  obtain ⟨p,hp,hpl,hl⟩ := seam (site f) g l h
  obtain ⟨q,hq,hqm,hm⟩ := seam (site f) g m h'
  have pq : q = p := Option.some.inj (hqm.symm.trans (hy.symm.trans hpl))
  subst q
  have aux (s t : List P) (hn : s.length = t.length) (u : P) (hu : u ∈ l)
      (cs : List.IsChain (follows (site f) g) (u::s))
      (ct : List.IsChain (follows (site f) g) (u::t))
      (sl : s ⊆ l) (tm : t ⊆ m) : s = t := by
    induction s generalizing t u with
    | nil => simpa using hn.symm
    | cons a s ih =>
      cases t with
      | nil => simp at hn
      | cons b t =>
        obtain ⟨ha,cs⟩ := List.isChain_cons_cons.mp cs
        obtain ⟨hb,ct⟩ := List.isChain_cons_cons.mp ct
        have al := sl (List.mem_cons_self (a := a) (l := s))
        have bm := tm (List.mem_cons_self (a := b) (l := t))
        obtain ⟨h₁,h₂⟩ := co_site e f g hg hb
        have act : color e f l (e.mate (f b)) = true := by
          rw [he]
          exact (used _ _ _ _).mpr ⟨b,bm,Or.inr rfl⟩
        have hba := ((active_pair e f g hg l h hs).2.1 u hu a al ha _ h₁).mp act
        have ba := f.injective (e.inv.injective (hba.resolve_left h₂))
        subst b
        exact congrArg (List.cons a) (ih t (by simpa using hn) a al cs ct
          (fun _ hi => sl (List.mem_cons.mpr (.inr hi)))
          (fun _ hi => tm (List.mem_cons.mpr (.inr hi))))
  exact aux l m len p hp hl hm (by exact fun _ ha => ha) (by exact fun _ ha => ha)

end PortLink
