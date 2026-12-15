import AstraLive.Replica
import Mathlib.Data.Fintype.Prod

namespace Nussbaum

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
  {F : G → Face n} {D : Set G} {V : Finset (Vertex n)}

theorem count_pairs {α : Type} [Fintype α] {C : Finset G}
    (hc : Largest D C) (x : α → Vertex n) (w : α → G)
    (hx : ∀ a, x a ∈ V)
    (hw : ∀ a b, x a = x b → w b - w a ∈ D)
    (decode : ∀ a b, x a = x b → w a = w b → a = b) :
    Fintype.card α ≤ V.card * C.card := by
  classical
  let B (v : Vertex n) : Finset G := Finset.univ.filter fun z => ∃ a, x a = v ∧ w a = z
  have hB (v : Vertex n) : Clique D (B v) := by
    intro z hz z' hz'
    obtain ⟨a, ha, rfl⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨b, hb, rfl⟩ := (Finset.mem_filter.mp hz').2
    exact hw a b (ha.trans hb.symm)
  have emb (v : Vertex n) : Nonempty (↥(B v) ↪ ↥C) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc.bound _ (hB v))
  let e (v : Vertex n) := Classical.choice (emb v)
  have mem (a : α) : w a ∈ B (x a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl, rfl⟩
  let f (a : α) : ↥V × ↥C := (⟨x a, hx a⟩, e (x a) ⟨w a, mem a⟩)
  have hi : Function.Injective f := by
    intro a b eq
    have ex : x a = x b := congrArg (fun p => p.1.val) eq
    have ew : e (x a) ⟨w a, mem a⟩ = e (x b) ⟨w b, mem b⟩ := congrArg Prod.snd eq
    apply decode a b ex
    have hb : w b ∈ B (x a) := by rw [ex]; exact mem b
    have he : e (x a) ⟨w b, hb⟩ = e (x b) ⟨w b, mem b⟩ := by
      exact (show ∀ (v v' : Vertex n), v = v' → ∀ (z : G) (m : z ∈ B v) (m' : z ∈ B v'),
        e v ⟨z, m⟩ = e v' ⟨z, m'⟩ from by rintro v _ rfl z m m'; rfl) _ _ ex _ hb (mem b)
    exact congrArg Subtype.val ((e (x a)).injective (ew.trans he.symm))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hi

/-- For a largest clique with minimal stabilizer we label a replica by
its face index plus the displacement from a representative translate.
Labels seen at any one vertex form a clique. -/
theorem terminal_count (hg : Graph F D) (inj : Function.Injective F)
    (hv : ∀ g x, Fits (F g) x → x ∈ V)
    (term : ¬∃ L : AddSubgroup G, Period D < L ∧ (L : Set G) ⊆ D) :
    Fintype.card G ≤ V.card := by
  classical
  obtain ⟨C, hc⟩ := choose_largest hg
  obtain ⟨y, hy⟩ := hc.vertices hg
  have pe := hc.period_eq hg term
  let d (t : G) := t - Function.invFun y (y t)
  have hd (t : G) : d t ∈ Period D :=
    hy.recover hc hg pe (Function.invFun_eq (f := y) ⟨t, rfl⟩).symm
  let g (a : G × ↥C) := a.1 + a.2.val
  let x (a : G × ↥C) := replica F D (g a) (y a.1)
  let w (a : G × ↥C) := g a + d a.1
  have hf (a : G × ↥C) : Fits (F (g a)) (x a) :=
    fit_replica (hy a.1 a.2.val a.2.property)
  have hw (a : G × ↥C) : w a - g a ∈ Period D := by simpa [w] using hd a.1
  have adj (a b : G × ↥C) (he : x a = x b) : w b - w a ∈ D := by
    have ha := hf a
    rw [he] at ha
    have hm := ha.meet (hf b)
    exact (hg _ _).mp (hg.shift (hw b) (hg.shift (hw a) hm.symm).symm)
  have decode (a b : G × ↥C) (he : x a = x b) (ew : w a = w b) : a = b := by
    have hp : g b - g a ∈ Period D := by
      have hp' := (Period D).sub_mem (hw a) (hw b)
      rw [ew] at hp'
      simpa using hp'
    have hm (p : G × ↥C) : g p - p.1 ∈ C := by simp [g]
    obtain ⟨eg, ey⟩ := hy.decode hc hg inj (hm a) (hm b) hp he
    have et : a.1 = b.1 := by
      change g a + (a.1 - Function.invFun y (y a.1)) =
        g b + (b.1 - Function.invFun y (y b.1)) at ew
      rw [eg, ey] at ew
      exact sub_left_inj.mp (add_left_cancel ew)
    apply Prod.ext et
    apply Subtype.ext
    change a.1 + a.2.val = b.1 + b.2.val at eg
    rw [et] at eg
    exact add_left_cancel eg
  have b := count_pairs hc x w (fun a => hv (g a) (x a) (hf a)) adj decode
  rw [Fintype.card_prod, Fintype.card_coe] at b
  exact Nat.le_of_mul_le_mul_right b (Finset.card_pos.mpr hc.pos)

end Nussbaum
