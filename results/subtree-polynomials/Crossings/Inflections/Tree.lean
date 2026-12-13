module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace NodeReliability

/-- The center, the two vertices of the length-two branch, and the ordinary leaves. -/
inductive V (m : ℕ) where
  | c | u | v | leaf (i : Fin m)
  deriving DecidableEq

def vertexEquiv (m : ℕ) : Option (Option (Option (Fin m))) ≃ V m where
  toFun
    | none => .c
    | some none => .u
    | some (some none) => .v
    | some (some (some i)) => .leaf i
  invFun
    | .c => none
    | .u => some none
    | .v => some (some none)
    | .leaf i => some (some (some i))
  left_inv := by rintro (_ | (_ | (_ | i))) <;> rfl
  right_inv := by intro x; cases x <;> rfl

instance (m : ℕ) : Fintype (V m) := Fintype.ofEquiv _ (vertexEquiv m)

theorem card_V (m : ℕ) : Fintype.card (V m) = m + 3 := by
  rw [← Fintype.card_congr (vertexEquiv m)]
  simp

def adjacent {m : ℕ} (x y : V m) : Prop :=
  (x = .c ∧ y ≠ .c ∧ y ≠ .v) ∨ (y = .c ∧ x ≠ .c ∧ x ≠ .v) ∨
    (x = .u ∧ y = .v) ∨ (x = .v ∧ y = .u)

/-- The tree with `m` ordinary leaves and the additional branch `c-u-v`. -/
def tree (m : ℕ) : SimpleGraph (V m) where
  Adj := adjacent
  symm := ⟨by
    intro x y h
    unfold adjacent at *
    tauto⟩
  loopless := ⟨by
    intro x
    cases x <;> simp [adjacent]⟩

private theorem tree_adj {m : ℕ} (x y : V m) : (tree m).Adj x y ↔ adjacent x y := Iff.rfl

private theorem reachable_preserves {α : Type} {G : SimpleGraph α} {P : α → Prop}
    (step : ∀ a b, G.Adj a b → P a → P b) {x y : α}
    (h : G.Reachable x y) (hx : P x) : P y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hx
  | cons e w ih => exact ih (step _ _ e hx)

open scoped Sym2 in
private theorem bridge_of_cut {α : Type} {G : SimpleGraph α} {x y : α}
    (P : α → Prop) (hx : P x) (hy : ¬ P y)
    (only : ∀ a b, G.Adj a b → P a → ¬ P b → s(a, b) = s(x, y)) :
    G.IsBridge s(x, y) := by
  rw [SimpleGraph.isBridge_iff]
  intro h
  apply hy
  refine reachable_preserves (P := P) (fun a b hab ha => ?_) h hx
  rw [SimpleGraph.deleteEdges_adj] at hab
  by_contra hb
  apply hab.2
  simpa only [Set.mem_singleton_iff] using only a b hab.1 ha hb

open scoped Sym2 in
theorem tree_isTree (m : ℕ) : (tree m).IsTree := by
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.c, ?_⟩
    intro w
    cases w with
    | c => exact SimpleGraph.Reachable.rfl
    | u => exact SimpleGraph.Adj.reachable (by simp [tree_adj, adjacent])
    | v =>
      have h₁ : (tree m).Adj .c .u := by simp [tree_adj, adjacent]
      have h₂ : (tree m).Adj .u .v := by simp [tree_adj, adjacent]
      exact h₁.reachable.trans h₂.reachable
    | leaf i => exact SimpleGraph.Adj.reachable (by simp [tree_adj, adjacent])
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    have hu : (tree m).IsBridge s(.u, .c) := by
      refine bridge_of_cut (fun a => a = .u ∨ a = .v) (Or.inl rfl) (by simp) ?_
      intro a b hab ha hb
      cases a <;> cases b <;> simp_all [tree_adj, adjacent]
    have hv : (tree m).IsBridge s(.v, .u) := by
      refine bridge_of_cut (fun a => a = .v) rfl (by simp) ?_
      intro a b hab ha hb
      cases a <;> cases b <;> simp_all [tree_adj, adjacent]
    have hl (i : Fin m) : (tree m).IsBridge s(.leaf i, .c) := by
      refine bridge_of_cut (fun a => a = .leaf i) rfl (by simp) ?_
      intro a b hab ha hb
      subst a
      cases b <;> simp_all [tree_adj, adjacent]
    intro x y h
    cases x <;> cases y <;> simp [tree_adj, adjacent] at h
    · rwa [Sym2.eq_swap]
    · rw [Sym2.eq_swap]; exact hl _
    · exact hu
    · rwa [Sym2.eq_swap]
    · exact hv
    · exact hl _

private abbrev induced {m : ℕ} (s : Finset (V m)) := (tree m).induce (s : Set (V m))

private theorem eq_singleton_of_isolated {m : ℕ} {s : Finset (V m)} {x : V m}
    (hx : x ∈ s) (h : (induced s).Connected)
    (isolated : ∀ y ∈ s, ¬ (tree m).Adj x y) : s = {x} := by
  ext y
  simp only [Finset.mem_singleton]
  constructor
  · intro hy
    let x' : (s : Set (V m)) := ⟨x, hx⟩
    let y' : (s : Set (V m)) := ⟨y, hy⟩
    have h' : y' = x' := reachable_preserves (P := fun a => a = x') (by
      intro a b hab ha
      subst a
      exact (isolated b.val b.property hab).elim) (h x' y') rfl
    exact congrArg Subtype.val h'
  · rintro rfl
    exact hx

private theorem connected_singleton {m : ℕ} (x : V m) : (induced {x}).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨x, by simp⟩, fun ⟨y, hy⟩ => ?_⟩
  have : y = x := by simpa using hy
  subst y
  exact SimpleGraph.Reachable.rfl

private theorem connected_with_center {m : ℕ} {s : Finset (V m)} (hc : .c ∈ s) :
    (induced s).Connected ↔ (.v ∈ s → .u ∈ s) := by
  constructor
  · intro h hv
    by_contra hu
    have hs := eq_singleton_of_isolated hv h (by
      intro y hy hAdj
      have : y = .u := by simpa [tree_adj, adjacent] using hAdj
      exact hu (this ▸ hy))
    simp [hs] at hc
  · intro h
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨.c, hc⟩, fun ⟨x, hx⟩ => ?_⟩
    cases x with
    | c => exact SimpleGraph.Reachable.rfl
    | u => exact SimpleGraph.Adj.reachable (by simp [tree_adj, adjacent])
    | v =>
      let u' : (s : Set (V m)) := ⟨.u, h hx⟩
      have h₁ : (induced s).Adj ⟨.c, hc⟩ u' := by
        simp [u', tree_adj, adjacent]
      have h₂ : (induced s).Adj u' ⟨.v, hx⟩ := by
        simp [u', tree_adj, adjacent]
      exact h₁.reachable.trans h₂.reachable
    | leaf i =>
      exact SimpleGraph.Adj.reachable (by simp [tree_adj, adjacent])

private theorem connected_without_center {m : ℕ} {s : Finset (V m)} (hc : .c ∉ s) :
    (induced s).Connected ↔ s.card = 1 ∨ (s ⊆ {.u, .v} ∧ s.Nonempty) := by
  constructor
  · intro h
    by_cases hl : ∃ i, V.leaf i ∈ s
    · obtain ⟨i, hi⟩ := hl
      left
      apply Finset.card_eq_one.mpr
      refine ⟨.leaf i, eq_singleton_of_isolated hi h ?_⟩
      intro y hy hAdj
      have hyc : y = .c := by simpa [tree_adj, adjacent] using hAdj
      exact hc (hyc ▸ hy)
    · right
      refine ⟨?_, ?_⟩
      · intro x hx
        cases x with
        | c => exact (hc hx).elim
        | u => simp
        | v => simp
        | leaf i => exact (hl ⟨i, hx⟩).elim
      · obtain ⟨⟨x, hx⟩⟩ := h.nonempty
        exact ⟨x, hx⟩
  · rintro (h | ⟨hsub, ⟨x, hx⟩⟩)
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
      exact connected_singleton a
    · rw [SimpleGraph.connected_iff]
      refine ⟨?_, ⟨⟨x, hx⟩⟩⟩
      intro ⟨a, ha⟩ ⟨b, hb⟩
      have hab₁ : a = .u ∨ a = .v := by simpa using hsub ha
      have hab₂ : b = .u ∨ b = .v := by simpa using hsub hb
      rcases hab₁ with rfl | rfl <;> rcases hab₂ with rfl | rfl
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable (by simp [tree_adj, adjacent])
      · exact SimpleGraph.Adj.reachable (by simp [tree_adj, adjacent])
      · exact SimpleGraph.Reachable.rfl

private def leafEmbedding (m : ℕ) : Fin m ↪ V m :=
  ⟨V.leaf, by intro i j h; simpa using h⟩

private def leaves (m : ℕ) : Finset (V m) := Finset.univ.map (leafEmbedding m)

private theorem mem_leaves {m : ℕ} {x : V m} : x ∈ leaves m ↔ ∃ i, x = .leaf i := by
  rw [leaves, Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ _, rfl⟩

@[simp] private theorem card_leaves (m : ℕ) : (leaves m).card = m := by
  simp [leaves]

private theorem univ_eq_core_insertions (m : ℕ) :
    (Finset.univ : Finset (V m)) = insert .c (insert .u (insert .v (leaves m))) := by
  ext x
  cases x <;> simp [mem_leaves]

private noncomputable def coreSum {m : ℕ} (f : Finset (V m) → ℝ) (t : Finset (V m)) : ℝ :=
  ((f t + f (insert .v t)) + (f (insert .u t) + f (insert .u (insert .v t)))) +
  ((f (insert .c t) + f (insert .c (insert .v t))) +
    (f (insert .c (insert .u t)) + f (insert .c (insert .u (insert .v t)))))

private theorem sum_by_core {m : ℕ} (f : Finset (V m) → ℝ) :
    ∑ s ∈ (Finset.univ : Finset (V m)).powerset, f s =
      ∑ t ∈ (leaves m).powerset, coreSum f t := by
  rw [univ_eq_core_insertions]
  have hc : V.c ∉ insert .u (insert .v (leaves m)) := by simp [mem_leaves]
  have hu : V.u ∉ insert .v (leaves m) := by simp [mem_leaves]
  have hv : V.v ∉ leaves m := by simp [mem_leaves]
  simp_rw [coreSum, Finset.sum_powerset_insert hc, Finset.sum_powerset_insert hu,
    Finset.sum_powerset_insert hv, ← Finset.sum_add_distrib]

private theorem subset_branch_iff_empty {m : ℕ} {t : Finset (V m)} (ht : t ⊆ leaves m) :
    (t ⊆ {.u, .v}) ↔ t = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := mem_leaves.mp (ht hx)
    simpa using h hx
  · rintro rfl
    exact Finset.empty_subset _

private theorem sum_leaf_weights {α : Type} [DecidableEq α] (s : Finset α) (p q : ℝ) :
    ∑ t ∈ s.powerset, p ^ t.card * q ^ (s.card - t.card) = (p + q) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    calc
      _ = (∑ t ∈ s.powerset, q * (p ^ t.card * q ^ (s.card - t.card))) +
          (∑ t ∈ s.powerset, p * (p ^ t.card * q ^ (s.card - t.card))) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro t ht
          have hcard := Finset.card_le_card (Finset.mem_powerset.mp ht)
          rw [show s.card + 1 - t.card = (s.card - t.card) + 1 by omega, pow_succ]
          ring
        · apply Finset.sum_congr rfl
          intro t ht
          have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
          rw [Finset.card_insert_of_notMem hat, Nat.add_sub_add_right, pow_succ]
          ring
      _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, ih, pow_succ]; ring

noncomputable def stateTerm {α : Type} (G : SimpleGraph α) (n : ℕ)
    (p q : ℝ) (s : Finset α) : ℝ := by
  classical
  exact if (G.induce (s : Set α)).Connected then p ^ s.card * q ^ (n - s.card) else 0

/-- A state is successful when the subgraph induced by its operating vertices is connected. -/
noncomputable def reliability {α : Type} [Fintype α] (G : SimpleGraph α) (p : ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset α).powerset, stateTerm G (Fintype.card α) p (1 - p) s

private theorem core_sum_terms {m : ℕ} {t : Finset (V m)} (ht : t ⊆ leaves m) (p q : ℝ) :
    coreSum (stateTerm (tree m) (m + 3) p q) t =
      (if t.card = 1 then p * q ^ (m + 2) else 0) +
      (if t = ∅ then 2 * p * q ^ (m + 2) + p ^ 2 * q ^ (m + 1) else 0) +
      (p * q ^ 2 + p ^ 2 * q + p ^ 3) * (p ^ t.card * q ^ (m - t.card)) := by
  have hc : V.c ∉ t := fun h => by simpa [mem_leaves] using ht h
  have hu : V.u ∉ t := fun h => by simpa [mem_leaves] using ht h
  have hv : V.v ∉ t := fun h => by simpa [mem_leaves] using ht h
  have huv : V.u ∉ insert .v t := by simp [hu]
  have hcv : V.c ∉ insert .v t := by simp [hc]
  have hcu : V.c ∉ insert .u t := by simp [hc]
  have hcuv : V.c ∉ insert .u (insert .v t) := by simp [hc]
  have hbranch := subset_branch_iff_empty ht
  have h₀ : (induced t).Connected ↔ t.card = 1 := by
    rw [connected_without_center hc, hbranch]
    simp
  have h_v : (induced (insert .v t)).Connected ↔ t = ∅ := by
    rw [connected_without_center hcv, Finset.card_insert_of_notMem hv]
    simp [Finset.insert_subset_iff, hbranch]
  have h_u : (induced (insert .u t)).Connected ↔ t = ∅ := by
    rw [connected_without_center hcu, Finset.card_insert_of_notMem hu]
    simp [Finset.insert_subset_iff, hbranch]
  have h_uv : (induced (insert .u (insert .v t))).Connected ↔ t = ∅ := by
    rw [connected_without_center hcuv, Finset.card_insert_of_notMem huv,
      Finset.card_insert_of_notMem hv]
    simp [Finset.insert_subset_iff, hbranch]
  have h_c : (induced (insert .c t)).Connected :=
    (connected_with_center (by simp)).mpr (by
      intro h
      exact (hv (by simpa using h)).elim)
  have h_cv : ¬ (induced (insert .c (insert .v t))).Connected := by
    rw [connected_with_center (by simp)]
    simp [hu]
  have h_cu : (induced (insert .c (insert .u t))).Connected :=
    (connected_with_center (by simp)).mpr (by simp)
  have h_cuv : (induced (insert .c (insert .u (insert .v t)))).Connected :=
    (connected_with_center (by simp)).mpr (by simp)
  have hcard : t.card ≤ m := by simpa using Finset.card_le_card ht
  have split_weight (r : ℕ) (hr : r ≤ 3) :
      p ^ (t.card + r) * q ^ (m + 3 - (t.card + r)) =
        p ^ r * q ^ (3 - r) * (p ^ t.card * q ^ (m - t.card)) := by
    rw [show m + 3 - (t.card + r) = (3 - r) + (m - t.card) by omega, pow_add, pow_add]
    ring
  simp only [coreSum, stateTerm, h₀, h_v, h_u, h_uv, h_c, h_cv, h_cu, h_cuv, ite_true,
    ite_false, Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hu,
    Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem huv,
    Finset.card_insert_of_notMem hcv, Finset.card_insert_of_notMem hcu,
    Finset.card_insert_of_notMem hcuv]
  by_cases h_empty : t = ∅
  · subst t
    simp [pow_add]
    ring
  · simp only [h_empty, ite_false, add_zero]
    rw [split_weight 1 (by decide), split_weight 2 (by decide), split_weight 3 (by decide)]
    by_cases h_one : t.card = 1
    · simp [h_one, show m + 3 - 1 = m + 2 by omega]
      ring
    · simp [h_one]
      ring

private theorem sum_singletons {α : Type} (s : Finset α) (w : ℝ) :
    ∑ t ∈ s.powerset, (if t.card = 1 then w else 0) = (s.card : ℝ) * w := by
  rw [← Finset.sum_filter]
  have hfilter : s.powerset.filter (fun t => t.card = 1) = s.powersetCard 1 := by
    ext t
    simp
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Nat.choose_one_right]

private theorem sum_empty_subset {α : Type} [DecidableEq α] (s : Finset α) (w : ℝ) :
    ∑ t ∈ s.powerset, (if t = ∅ then w else 0) = w := by
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro t _ ht
    simp [ht]
  · simp

/-- The node reliability polynomial of `tree m`, expressed in `1 - p`. -/
theorem tree_formula (m : ℕ) (p : ℝ) : reliability (tree m) p =
    1 - 2 * (1 - p) + 2 * (1 - p)^2 - (1 - p)^3 + (1 - p)^(m + 1) +
      (m : ℝ) * (1 - p)^(m + 2) - ((m : ℝ) + 1) * (1 - p)^(m + 3) := by
  let q : ℝ := 1 - p
  have hpq : p + q = 1 := by dsimp [q]; ring
  change reliability (tree m) p = 1 - 2 * q + 2 * q^2 - q^3 + q^(m + 1) +
    (m : ℝ) * q^(m + 2) - ((m : ℝ) + 1) * q^(m + 3)
  rw [reliability, card_V, sum_by_core]
  calc
    _ = ∑ t ∈ (leaves m).powerset,
        ((if t.card = 1 then p * q ^ (m + 2) else 0) +
        (if t = ∅ then 2 * p * q ^ (m + 2) + p ^ 2 * q ^ (m + 1) else 0) +
        (p * q ^ 2 + p ^ 2 * q + p ^ 3) * (p ^ t.card * q ^ (m - t.card))) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact core_sum_terms (Finset.mem_powerset.mp ht) p q
    _ = _ := by
      have hweights : ∑ t ∈ (leaves m).powerset, p ^ t.card * q ^ (m - t.card) = (p + q)^m := by
        simpa only [card_leaves] using sum_leaf_weights (leaves m) p q
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_singletons, sum_empty_subset,
        ← Finset.mul_sum, hweights, hpq, one_pow, mul_one, card_leaves]
      have hp : p = 1 - q := by dsimp [q]; ring
      rw [hp]
      simp only [pow_add]
      ring

end NodeReliability
