import AstraLive.Reset

namespace Nussbaum

variable {G : Type} [AddCommGroup G] {n : ℕ} {F : G → Face n}
  {D : Set G} {C : Finset G} {t u g : G}

def Clique (D : Set G) (C : Finset G) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, b - a ∈ D

structure Largest (D : Set G) (C : Finset G) : Prop where
  adj : Clique D C
  pos : C.Nonempty
  bound : ∀ B, Clique D B → B.card ≤ C.card

theorem choose_largest [Fintype G] (hg : Graph F D) : ∃ C, Largest D C := by
  classical
  let A := (Finset.univ : Finset G).powerset.filter (Clique D)
  have memA (B : Finset G) : B ∈ A ↔ Clique D B := by simp [A]
  have one : ({0} : Finset G) ∈ A := by
    rw [memA]
    simpa [Clique] using hg.zero
  obtain ⟨C, hC, hb⟩ := Finset.exists_max_image A Finset.card ⟨_, one⟩
  refine ⟨C, (memA C).mp hC, Finset.card_pos.mp ?_, fun B h => hb B ((memA B).mpr h)⟩
  simpa using hb _ one

theorem Largest.include_of_adj (hc : Largest D C) (hg : Graph F D)
    (hadj : ∀ a ∈ C, g - a ∈ D) : g ∈ C := by
  classical
  by_contra hn
  have hi : Clique D (insert g C) := by
    intro a ha' b hb'
    rcases Finset.mem_insert.mp ha' with rfl | ha <;>
      rcases Finset.mem_insert.mp hb' with rfl | hb
    · simpa using hg.zero
    · simpa using hg.neg (hadj b hb)
    · exact hadj _ ha
    · exact hc.adj _ ha _ hb
  have h := hc.bound _ hi
  rw [Finset.card_insert_of_notMem hn] at h
  omega

theorem Largest.closed (hc : Largest D C) (hg : Graph F D)
    {c : G} (hm : c ∈ C) (hp : g - c ∈ Period D) : g ∈ C := by
  apply hc.include_of_adj hg
  intro a ha
  exact (hg _ _).mp (hg.shift hp ((hg _ _).mpr (hc.adj a ha c hm)))

theorem Largest.period_eq (hc : Largest D C) (hg : Graph F D)
    (term : ¬∃ L : AddSubgroup G, Period D < L ∧ (L : Set G) ⊆ D) :
    Period (C : Set G) = Period D := by
  have le : Period D ≤ Period (C : Set G) := by
    intro d hd a
    constructor
    · intro ha
      exact hc.closed hg (c := a + d) ha (by simpa using (Period D).neg_mem hd)
    · intro ha
      exact hc.closed hg (c := a) ha (by simpa)
  refine le_antisymm ?_ le
  by_contra hn
  apply term
  refine ⟨Period (C : Set G), lt_of_le_not_ge le hn, ?_⟩
  intro d hd
  obtain ⟨c, h⟩ := hc.pos
  have ht : c + d ∈ C := (hd c).mpr h
  simpa using hc.adj c h (c + d) ht

def Covers (F : G → Face n) (C : Finset G) (y : G → Vertex n) : Prop :=
  ∀ t c, c ∈ C → Fits (F (t + c)) (y t)

theorem Largest.vertices (hc : Largest D C) (hg : Graph F D) :
    ∃ y, Covers F C y := by
  have common (t : G) : ∃ x, ∀ c ∈ C, Fits (F (t + c)) x := by
    apply consensus (fun c => F (t + c)) (C : Set G)
    intro a ha b hb
    apply (hg _ _).mpr
    simpa using hc.adj a ha b hb
  exact ⟨fun t => (common t).choose, fun t => (common t).choose_spec⟩

variable {y : G → Vertex n}

theorem Covers.class_fit (hy : Covers F C y) (hc : Largest D C) (hg : Graph F D)
    (hm : g - t ∈ C) (hp : u - g ∈ Period D) : Fits (F u) (y t) := by
  have hu : u - t ∈ C := hc.closed hg hm (by simpa)
  simpa using hy t _ hu

theorem Covers.translate (hy : Covers F C y) (hc : Largest D C) (hg : Graph F D)
    (eq : y t = y u) {a : G} (ha : a ∈ C) : a + (t - u) ∈ C := by
  apply hc.include_of_adj hg
  intro b hb
  have ht := hy t a ha
  rw [eq] at ht
  have e : a + (t - u) - b = t + a - (u + b) := by abel
  rw [e, ← hg]
  exact (hy u b hb).meet ht

theorem Covers.recover (hy : Covers F C y) (hc : Largest D C) (hg : Graph F D)
    (pe : Period (C : Set G) = Period D) (eq : y t = y u) : t - u ∈ Period D := by
  rw [← pe]
  intro a
  constructor
  · intro ha
    have h := hy.translate hc hg eq.symm (a := a + (t - u)) ha
    rwa [add_assoc, sub_add_sub_cancel, sub_self, add_zero] at h
  · exact hy.translate hc hg eq

end Nussbaum
