import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
import AstraLive.GapModel

namespace OMA.S_mo_221066

noncomputable section

open Sym2

section

variable {n : ℕ} {C : Graph n → Graph n}

private theorem edges_pair (G : Graph n) (x y : Fin n) :
    s(x, y) ∈ edges G ↔ G.Adj x y := by
  classical
  simp [edges]

private theorem moved_adj (p : Equiv.Perm (Fin n)) (G : Graph n) (x y : Fin n) :
    (relabel p G).Adj (p x) (p y) ↔ G.Adj x y := by
  simp [relabel, SimpleGraph.map, Relation.Map, ← and_assoc]
  exact fun h => h.ne

private theorem undo_pair (p : Equiv.Perm (Fin n)) (e : Sym2 (Fin n)) :
    Sym2.map p.symm (Sym2.map p e) = e := by
  refine Sym2.inductionOn e ?_
  intro x y
  change s(p.symm (p x), p.symm (p y)) = s(x, y)
  simp

private theorem edges_relabel (p : Equiv.Perm (Fin n)) (G : Graph n) :
    edges (relabel p G) = (edges G).image (Sym2.map p) := by
  have hm (e : Sym2 (Fin n)) :
      Sym2.map p e ∈ edges (relabel p G) ↔ e ∈ edges G := by
    refine Sym2.inductionOn e ?_
    intro x y
    change s(p x, p y) ∈ edges (relabel p G) ↔ s(x, y) ∈ edges G
    rw [edges_pair, edges_pair, moved_adj]
  ext e
  rw [Finset.mem_image]
  constructor
  · intro he
    have hi : Sym2.map p (Sym2.map p.symm e) = e := undo_pair p.symm e
    refine ⟨Sym2.map p.symm e, (hm _).mp ?_, hi⟩
    rw [hi]
    exact he
  · rintro ⟨f, hf, rfl⟩
    exact (hm f).mpr hf

private theorem moved_card (p : Equiv.Perm (Fin n)) (G : Graph n) :
    (edges (relabel p G)).card = (edges G).card := by
  have hi : Function.LeftInverse (Sym2.map p.symm) (Sym2.map p) := undo_pair p
  rw [edges_relabel]
  exact Finset.card_image_of_injective _ hi.injective

private theorem canonical_card (hc : IsCanonical C) (G : Graph n) :
    (edges (C G)).card = (edges G).card := by
  obtain ⟨p, hp⟩ := hc.1 G
  rw [hp, moved_card]

private theorem relabel_refl (G : Graph n) :
    relabel (Equiv.refl (Fin n)) G = G := by
  ext x y
  exact moved_adj (Equiv.refl (Fin n)) G x y

private theorem edge_total (G H : Graph n) :
    edgeDifference G H + 2 * overlap G H = (edges G).card + (edges H).card := by
  have split (A B : Finset (Sym2 (Fin n))) :
      (A \ B).card + (A ∩ B).card = A.card := by
    have hd : Disjoint (A \ B) (A ∩ B) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp hf).2
    have hu : (A \ B) ∪ (A ∩ B) = A := by
      ext e
      by_cases he : e ∈ B <;> simp [he]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hd : Disjoint (edges G \ edges H) (edges H \ edges G) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_sdiff.mp hf).1
  have h₁ := split (edges G) (edges H)
  have h₂ := split (edges H) (edges G)
  rw [Finset.inter_comm (edges H) (edges G)] at h₂
  rw [edgeDifference, Finset.card_union_of_disjoint hd, overlap]
  omega

private theorem moved_total (G H : Graph n) (p q : Equiv.Perm (Fin n)) :
    edgeDifference (relabel p G) (relabel q H) +
      2 * overlap (relabel p G) (relabel q H) =
        (edges G).card + (edges H).card := by
  rw [edge_total, moved_card, moved_card]

private theorem edit_bound (G H : Graph n) (p q : Equiv.Perm (Fin n)) :
    editDistance G H ≤ edgeDifference (relabel p G) (relabel q H) := by
  unfold editDistance
  exact Finset.inf'_le _ (Finset.mem_univ (p, q))

private theorem overlap_bound (G H : Graph n) (p q : Equiv.Perm (Fin n)) :
    overlap (relabel p G) (relabel q H) ≤ bestOverlap G H := by
  have bound (f : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℕ) :
      f (p, q) ≤ Finset.univ.sup f := by
    exact Finset.le_sup (f := f) (Finset.mem_univ (p, q))
  have h := bound (fun r => overlap (relabel r.1 G) (relabel r.2 H))
  unfold bestOverlap
  exact h

private theorem optimum_total (G H : Graph n) :
    editDistance G H + 2 * bestOverlap G H = (edges G).card + (edges H).card := by
  have h₁ : bestOverlap G H ≤
      ((edges G).card + (edges H).card - editDistance G H) / 2 := by
    unfold bestOverlap
    apply Finset.sup_le
    intro r _
    have hd := edit_bound G H r.1 r.2
    have ht := moved_total G H r.1 r.2
    omega
  have h₂ : (edges G).card + (edges H).card - 2 * bestOverlap G H ≤
      editDistance G H := by
    unfold editDistance
    apply Finset.le_inf'
    intro r _
    have ho := overlap_bound G H r.1 r.2
    have ht := moved_total G H r.1 r.2
    omega
  have hd := edit_bound G H (Equiv.refl _) (Equiv.refl _)
  have ht := moved_total G H (Equiv.refl _) (Equiv.refl _)
  omega

private theorem edit_le_matrix (hc : IsCanonical C) (G H : Graph n) :
    editDistance G H ≤ matrixDistance C G H := by
  obtain ⟨p, hp⟩ := hc.1 G
  obtain ⟨q, hq⟩ := hc.1 H
  rw [matrixDistance, hp, hq]
  exact edit_bound G H p q

private theorem gap_formula (hc : IsCanonical C) (G H : Graph n) :
    (matrixDistance C G H : ℝ) - (editDistance G H : ℝ) =
      2 * ((bestOverlap G H : ℝ) - (overlap (C G) (C H) : ℝ)) := by
  have hn : matrixDistance C G H + 2 * overlap (C G) (C H) =
      editDistance G H + 2 * bestOverlap G H := by
    rw [optimum_total, matrixDistance, edge_total, canonical_card hc, canonical_card hc]
  have hr : (matrixDistance C G H : ℝ) + 2 * (overlap (C G) (C H) : ℝ) =
      (editDistance G H : ℝ) + 2 * (bestOverlap G H : ℝ) := by
    exact_mod_cast hn
  linarith only [hr]

private theorem preserve_subset (hc : IsCanonical C)
    (opt : ∀ G H, matrixDistance C G H ≤ editDistance G H)
    (G H : Graph n) (hsub : edges G ⊆ edges H) :
    edges (C G) ⊆ edges (C H) := by
  have he := edit_bound G H (Equiv.refl _) (Equiv.refl _)
  rw [relabel_refl, relabel_refl] at he
  have hm : edgeDifference (C G) (C H) ≤ edgeDifference G H :=
    (opt G H).trans he
  have h₁ := edge_total G H
  have h₂ := edge_total (C G) (C H)
  rw [canonical_card hc, canonical_card hc] at h₂
  unfold overlap at h₁ h₂
  have hi : edges G ∩ edges H = edges G := by
    ext e
    exact ⟨fun h => (Finset.mem_inter.mp h).1,
      fun h => Finset.mem_inter.mpr ⟨h, hsub h⟩⟩
  rw [hi] at h₁
  have hEq : edges (C G) ∩ edges (C H) = edges (C G) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e h
      exact (Finset.mem_inter.mp h).1
    · rw [canonical_card hc]
      omega
  intro e h
  have h' : e ∈ edges (C G) ∩ edges (C H) := by
    rw [hEq]
    exact h
  exact (Finset.mem_inter.mp h').2

private theorem interval_obstruction {α : Type} [DecidableEq α]
    (L U X Y Z : Finset α) (hl : L.card = 2) (hu : U.card = 4)
    (hx : L ⊆ X ∧ X ⊆ U ∧ X.card = 3)
    (hy : L ⊆ Y ∧ Y ⊆ U ∧ Y.card = 3)
    (hz : L ⊆ Z ∧ Z ⊆ U ∧ Z.card = 3)
    (hne : X ≠ Y ∧ X ≠ Z ∧ Y ≠ Z) : False := by
  have pick (V : Finset α) (hv : L ⊆ V ∧ V ⊆ U ∧ V.card = 3) :
      ∃ x ∈ U \ L, V = insert x L := by
    have hc : (V \ L).card = 1 := by
      rw [Finset.card_sdiff_of_subset hv.1, hv.2.2, hl]
    obtain ⟨x, he⟩ := Finset.card_eq_one.mp hc
    have hmem : x ∈ V \ L := by rw [he]; simp
    obtain ⟨hV, hL⟩ := Finset.mem_sdiff.mp hmem
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hv.2.1 hV, hL⟩, ?_⟩
    ext y
    by_cases h : y ∈ L
    · simp [h, hv.1 h]
    · have hh : y ∈ V \ L ↔ y ∈ ({x} : Finset α) := by rw [he]
      simpa [h] using hh
  obtain ⟨x, mx, ex⟩ := pick X hx
  obtain ⟨y, my, ey⟩ := pick Y hy
  obtain ⟨z, mz, ez⟩ := pick Z hz
  have hxy : x ≠ y := by
    intro h
    exact hne.1 (by rw [ex, ey, h])
  have hxz : x ≠ z := by
    intro h
    exact hne.2.1 (by rw [ex, ez, h])
  have hyz : y ≠ z := by
    intro h
    exact hne.2.2 (by rw [ey, ez, h])
  have hs : ({x, y, z} : Finset α) ⊆ U \ L := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hlu : L ⊆ U := fun _ h => hx.2.1 (hx.1 h)
  have hthree : ({x, y, z} : Finset α).card = 3 := by
    simp [hxy, hxz, hyz]
  have hb := Finset.card_le_card hs
  rw [hthree, Finset.card_sdiff_of_subset hlu, hu, hl] at hb
  omega

private theorem loop_ne (x : Fin n) {u v : Fin n} (h : u ≠ v) :
    s(x, x) ≠ s(u, v) := by
  intro he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h rfl

private theorem realize_edges (E : Finset (Sym2 (Fin n)))
    (h : ∀ x : Fin n, s(x, x) ∉ E) : ∃ G : Graph n, edges G = E := by
  refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n))), ?_⟩
  ext e
  refine Sym2.inductionOn e ?_
  intro x y
  rw [edges_pair]
  by_cases he : x = y
  · subst y
    simp [h x]
  · simp [SimpleGraph.fromEdgeSet, he]

private theorem canonical_three (hc : IsCanonical C) (G : Graph n)
    (a b c d e f : Fin n) (h : edges G = {s(a, b), s(c, d), s(e, f)}) :
    ∃ p : Equiv.Perm (Fin n), edges (C G) =
      {s(p a, p b), s(p c, p d), s(p e, p f)} := by
  obtain ⟨p, hp⟩ := hc.1 G
  refine ⟨p, ?_⟩
  rw [hp, edges_relabel, h]
  simp only [Finset.image_insert, Finset.image_singleton]; rfl

private theorem triangle_meets (a b c : Fin n) (e f : Sym2 (Fin n))
    (he : e ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n))))
    (hf : f ∈ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 (Fin n)))) :
    ∃ x : Fin n, x ∈ e ∧ x ∈ f := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  · exact ⟨a, by simp [Sym2.mem_iff]⟩
  · exact ⟨a, by simp [Sym2.mem_iff]⟩
  · exact ⟨b, by simp [Sym2.mem_iff]⟩
  · exact ⟨a, by simp [Sym2.mem_iff]⟩
  · exact ⟨a, by simp [Sym2.mem_iff]⟩
  · exact ⟨c, by simp [Sym2.mem_iff]⟩
  · exact ⟨b, by simp [Sym2.mem_iff]⟩
  · exact ⟨c, by simp [Sym2.mem_iff]⟩
  · exact ⟨b, by simp [Sym2.mem_iff]⟩

private theorem distinct_middle (hc : IsCanonical C) (S T P : Graph n)
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d)
    (hS : edges S = {s(a, b), s(a, c), s(a, d)})
    (hT : edges T = {s(a, b), s(a, c), s(b, c)})
    (hP : edges P = {s(a, b), s(a, d), s(b, c)}) :
    edges (C S) ≠ edges (C T) ∧ edges (C S) ≠ edges (C P) ∧
      edges (C T) ≠ edges (C P) := by
  obtain ⟨p, ep⟩ := canonical_three hc S a b a c a d hS
  obtain ⟨q, eq⟩ := canonical_three hc T a b a c b c hT
  obtain ⟨r, er⟩ := canonical_three hc P a b a d b c hP
  have center : ∀ e ∈ edges (C S), p a ∈ e := by
    rw [ep]
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [Sym2.mem_iff]
  have apart (x : Fin n) (hx : x ∈ s(r a, r d)) (hy : x ∈ s(r b, r c)) :
      False := by
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with h | h
    · rw [h] at hy
      exact hy.elim (fun e => hab (r.injective e)) (fun e => hac (r.injective e))
    · rw [h] at hy
      exact hy.elim (fun e => hbd (r.injective e.symm))
        (fun e => hcd (r.injective e.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, eq] at center
    have h₁ := center s(q a, q b) (by simp)
    have h₂ := center s(q a, q c) (by simp)
    have h₃ := center s(q b, q c) (by simp)
    simp only [Sym2.mem_iff] at h₁ h₂ h₃
    rcases h₁ with ha | hb
    · rw [ha] at h₃
      exact h₃.elim (fun e => hab (q.injective e)) (fun e => hac (q.injective e))
    · rw [hb] at h₂
      exact h₂.elim (fun e => hab (q.injective e.symm)) (fun e => hbc (q.injective e))
  · intro h
    rw [h, er] at center
    exact apart (p a) (center s(r a, r d) (by simp)) (center s(r b, r c) (by simp))
  · intro h
    rw [← h, eq] at er
    obtain ⟨x, hx, hy⟩ := triangle_meets (q a) (q b) (q c) s(r a, r d) s(r b, r c)
      (by rw [er]; simp) (by rw [er]; simp)
    exact apart x hx hy

private theorem exists_strict (hc : IsCanonical C) (hn : 4 ≤ n) :
    ∃ G H : Graph n, editDistance G H < matrixDistance C G H := by
  by_contra hnone
  have opt (G H : Graph n) : matrixDistance C G H ≤ editDistance G H :=
    le_of_not_gt fun h => hnone ⟨G, H, h⟩
  have keep := preserve_subset hc opt
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have hac : a ≠ c := by simp [a, c]
  have had : a ≠ d := by simp [a, d]
  have hbc : b ≠ c := by simp [b, c]
  have hbd : b ≠ d := by simp [b, d]
  have hcd : c ≠ d := by simp [c, d]
  obtain ⟨A, hA⟩ := realize_edges {s(a, b), s(a, c)}
    (fun x => by simp [loop_ne x hab, loop_ne x hac])
  obtain ⟨B, hB⟩ := realize_edges {s(a, b), s(a, c), s(a, d), s(b, c)}
    (fun x => by simp [loop_ne x hab, loop_ne x hac, loop_ne x had, loop_ne x hbc])
  obtain ⟨S, hS⟩ := realize_edges {s(a, b), s(a, c), s(a, d)}
    (fun x => by simp [loop_ne x hab, loop_ne x hac, loop_ne x had])
  obtain ⟨T, hT⟩ := realize_edges {s(a, b), s(a, c), s(b, c)}
    (fun x => by simp [loop_ne x hab, loop_ne x hac, loop_ne x hbc])
  obtain ⟨P, hP⟩ := realize_edges {s(a, b), s(a, d), s(b, c)}
    (fun x => by simp [loop_ne x hab, loop_ne x had, loop_ne x hbc])
  have hne := distinct_middle hc S T P a b c d hab hac hbc hbd hcd hS hT hP
  have hmove : edges (relabel (Equiv.swap c d) A) = {s(a, b), s(a, d)} := by
    rw [edges_relabel, hA, Finset.image_insert, Finset.image_singleton]
    change ({s(Equiv.swap c d a, Equiv.swap c d b),
      s(Equiv.swap c d a, Equiv.swap c d c)} : Finset (Sym2 (Fin n))) = _
    simp [Equiv.swap_apply_def, hac, had, hbc, hbd]
  have hap : edges (C A) ⊆ edges (C P) := by
    rw [← hc.2 A (Equiv.swap c d)]
    apply keep
    rw [hmove, hP]
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    tauto
  refine interval_obstruction (edges (C A)) (edges (C B))
    (edges (C S)) (edges (C T)) (edges (C P)) ?_ ?_
    ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨hap, ?_, ?_⟩ hne
  all_goals
    first
    | (apply keep
       intro e he
       simp only [hA, hB, hS, hT, hP, Finset.mem_insert, Finset.mem_singleton] at he ⊢
       tauto)
    | (rw [canonical_card hc]
       simp [hA, hB, hS, hT, hP, Sym2.eq_iff, hab, hac, had, hbc, hbd, hcd])

private theorem iid_apply (law : PMF (Graph n)) (G H : Graph n) :
    iidLaw law (G, H) = law G * law H := by
  classical
  rw [iidLaw, PMF.bind_apply, tsum_eq_single G]
  · rw [PMF.map_apply, tsum_eq_single H]
    · simp
    · intro Y hY
      simp [hY, Ne.symm hY]
  · intro X hX
    rw [PMF.map_apply]
    simp [hX, Ne.symm hX]

end

open scoped ENNReal

private theorem positive_law (α : Type) [Fintype α] [Nonempty α] :
    ∃ μ : PMF α, ∀ x : α, 0 < (μ x).toReal := by
  classical
  let w : ℝ≥0∞ := (Fintype.card α : ℝ≥0∞)⁻¹
  have hn : Fintype.card α ≠ 0 := Fintype.card_ne_zero
  have hn' : (Fintype.card α : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast hn
  have hsum : (∑ _x : α, w) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hn' (ENNReal.natCast_ne_top _)
  have hw : w ≠ 0 := by
    intro hz
    simp [hz] at hsum
  let μ : PMF α := PMF.ofFintype (fun _ : α => w) hsum
  refine ⟨μ, ?_⟩
  intro x
  apply ENNReal.toReal_pos
  · change w ≠ 0
    exact hw
  · exact PMF.apply_ne_top μ x

theorem main :
    ∀ n : ℕ, ∀ label : Graph n → Graph n, IsCanonical label →
      (∀ μ : PMF (Graph n × Graph n),
        0 ≤ expectedGap label μ ∧
        expectedGap label μ =
          2 * ∑ z, (μ z).toReal *
            ((bestOverlap z.1 z.2 : ℝ) - ↑(overlap (label z.1) (label z.2)))) ∧
      (4 ≤ n → ∃ ν ξ : PMF (Graph n),
        expectedGap label (iidLaw ν) = 0 ∧ 0 < expectedGap label (iidLaw ξ)) := by
  classical
  intro n C hc
  have nonneg (law : PMF (Graph n × Graph n)) (p : Graph n × Graph n) :
      0 ≤ (law p).toReal *
        ((matrixDistance C p.1 p.2 : ℝ) - (editDistance p.1 p.2 : ℝ)) := by
    apply mul_nonneg ENNReal.toReal_nonneg
    apply sub_nonneg.mpr
    exact_mod_cast edit_le_matrix hc p.1 p.2
  constructor
  · intro law
    unfold expectedGap
    constructor
    · exact Finset.sum_nonneg fun p _ => nonneg law p
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [gap_formula hc]
      exact mul_left_comm _ _ _
  · intro hn
    obtain ⟨G, H, hstrict⟩ := exists_strict hc hn
    let D : Graph n := ⊥
    letI : Nonempty (Graph n) := ⟨D⟩
    obtain ⟨μ, hpos⟩ := positive_law (Graph n)
    refine ⟨PMF.pure D, μ, ?_, ?_⟩
    · have hm : matrixDistance C D D = 0 := by
        simp [matrixDistance, edgeDifference]
      have he : editDistance D D = 0 := by
        have h := edit_le_matrix hc D D
        omega
      unfold expectedGap
      apply Finset.sum_eq_zero
      rintro ⟨X, Y⟩ _
      rw [iid_apply]
      by_cases hx : X = D
      · subst X
        by_cases hy : Y = D
        · subst Y
          simp [hm, he]
        · simp [PMF.pure_apply, hy]
      · simp [PMF.pure_apply, hx]
    · unfold expectedGap
      refine Finset.sum_pos' (fun p _ => nonneg (iidLaw μ) p) ?_
      refine ⟨(G, H), Finset.mem_univ _, ?_⟩
      apply mul_pos
      · rw [iid_apply, ENNReal.toReal_mul]
        exact mul_pos (hpos G) (hpos H)
      · apply sub_pos.mpr
        exact_mod_cast hstrict

end

end OMA.S_mo_221066
