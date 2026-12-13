module

public import Crossings.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Option

@[expose] public section

noncomputable section
namespace Crossings
open SimpleGraph Finset
variable {V : Type}

/-- Add the universal vertex `none`, keeping the original graph on the vertices `some v`. -/
def cone (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some a, some b => G.Adj a b
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    intro a
    cases a
    · exact id
    · exact G.loopless.irrefl _⟩

/-- The universal vertex makes every cone connected. -/
theorem cone_connected (G : SimpleGraph V) : (cone G).Connected := by
  apply Connected.of_isUniversal (v := none)
  intro a ha
  cases a
  · exact (ha rfl).elim
  · trivial

private theorem induce_cone_connected (G : SimpleGraph V) (s : Set (Option V))
    (hs : none ∈ s) : ((cone G).induce s).Connected := by
  apply Connected.of_isUniversal (v := ⟨none, hs⟩)
  rintro ⟨a, ha⟩ h
  cases a
  · exact (h (Subtype.ext rfl)).elim
  · trivial

/-- A cone has all the original edges and one edge to the new vertex for each old vertex. -/
theorem cone_edges [Fintype V] (G : SimpleGraph V) :
    Nat.card (cone G).edgeSet = Nat.card G.edgeSet + Fintype.card V := by
  let f : Sym2 V ↪ Sym2 (Option V) := Function.Embedding.some.sym2Map
  let spoke : V → Sym2 (Option V) := fun v => s(none, some v)
  have hspoke : Function.Injective spoke := by
    intro a b h
    simpa [spoke, Sym2.eq_iff] using h
  have hsplit : (cone G).edgeSet = f '' G.edgeSet ∪ Set.range spoke := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      cases a <;> cases b <;>
        simp [f, spoke, Set.mem_image, Set.mem_range, Sym2.exists, mem_edgeSet, cone]
      grind [G.adj_comm]
  have hdisj : Disjoint (f '' G.edgeSet) (Set.range spoke) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e, _, rfl⟩ ⟨a, h⟩
    induction e using Sym2.inductionOn with
    | _ b c =>
      simp [spoke, f] at h
  simp only [Nat.card_coe_set_eq]
  rw [hsplit, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ f.injective, Set.ncard_range_of_injective hspoke,
    Nat.card_eq_fintype_card]

/-- Connected subsets containing the universal vertex contribute `x * (1 + x)^|V|`. -/
theorem C_cone [Fintype V] (G : SimpleGraph V) (x : ℝ) :
    C (cone G) x = C G x + x * (1 + x)^(Fintype.card V) := by
  classical
  let s : Finset (Option V) := (univ : Finset V).map Function.Embedding.some
  have hnone : none ∉ s := by simp [s]
  have huniv : (univ : Finset (Option V)) = insert none s := by
    rw [univ_option]
    change cons none s hnone = insert none s
    exact cons_eq_insert _ _ _
  have hmass : mass (cone G) x s = C G x :=
    mass_map Function.Embedding.some (fun _ _ => Iff.rfl) x univ
  have hpow : ∑ u ∈ s.powerset, x ^ u.card = (1 + x) ^ s.card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ => x) s).symm
  have hcard : s.card = Fintype.card V := card_map _
  calc
    C (cone G) x = mass (cone G) x s + ∑ u ∈ s.powerset, term (cone G) x (insert none u) := by
      rw [C, huniv, mass, sum_powerset_insert hnone]
      rfl
    _ = C G x + ∑ u ∈ s.powerset, x * x ^ u.card := by
      rw [hmass]
      congr 1
      apply sum_congr rfl
      intro u hu
      have hmem : none ∈ (↑(insert none u) : Set (Option V)) := by simp
      rw [term, ite_eq_left (induce_cone_connected G _ hmem),
        card_insert_of_notMem (notMem_mono (mem_powerset.mp hu) hnone), pow_succ']
    _ = C G x + x * (1 + x) ^ Fintype.card V := by rw [← mul_sum, hpow, hcard]

end Crossings
