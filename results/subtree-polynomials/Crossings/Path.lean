module

public import Crossings.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace Crossings

open SimpleGraph Finset

private theorem path_connected_spanning {n : ℕ} {s : Finset (Fin (n + 2))}
    (h : ((pathGraph (n + 2)).induce (s : Set (Fin (n + 2)))).Connected)
    (hzero : (0 : Fin (n + 2)) ∈ s) (hlast : Fin.last (n + 1) ∈ s) : s = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra missing
  have hwalk {u v : (s : Set (Fin (n + 2)))}
      (walk : ((pathGraph (n + 2)).induce (s : Set (Fin (n + 2)))).Walk u v) :
      u.val.val < i.val → v.val.val < i.val := by
    induction walk with
    | nil => exact id
    | @cons u v w adjacent _ ih =>
        intro hu
        apply ih
        have hne : v.val.val ≠ i.val := by
          intro heq
          have hi : v.val = i := Fin.ext heq
          exact missing (hi ▸ v.property)
        have hstep := pathGraph_adj.mp (SimpleGraph.induce_adj.mp adjacent)
        omega
  have hpos : 0 < i.val := by
    by_contra! hle
    have hi : (0 : Fin (n + 2)) = i := Fin.ext (by simp; omega)
    exact missing (hi ▸ hzero)
  obtain ⟨walk⟩ := h.preconnected ⟨0, hzero⟩ ⟨Fin.last (n + 1), hlast⟩
  have hend : n + 1 < i.val := hwalk walk hpos
  omega

private theorem path_term_univ (n : ℕ) (x : ℝ) :
    term (pathGraph (n + 2)) x univ = x ^ (n + 2) := by
  classical
  have h : ((pathGraph (n + 2)).induce (univ : Finset (Fin (n + 2)))).Connected := by
    rw [Finset.coe_univ]
    exact (induceUnivIso _).connected_iff.mpr (connected_pathGraph_add_one (n + 1))
  simp [term, h]

/-- The second difference counts the connected subsets containing both path endpoints. -/
theorem path_difference (n : ℕ) (x : ℝ) :
    C (pathGraph (n + 2)) x + C (pathGraph n) x -
      (C (pathGraph (n + 1)) x + C (pathGraph (n + 1)) x) = x ^ (n + 2) := by
  classical
  let left : Finset (Fin (n + 2)) := Iio (Fin.last (n + 1))
  let right : Finset (Fin (n + 2)) := Ioi 0
  let middle : Fin n ↪ Fin (n + 2) := (Fin.succEmb n).trans Fin.castSuccEmb
  have hleft : mass (pathGraph (n + 2)) x left = C (pathGraph (n + 1)) x := by
    dsimp only [left]
    rw [Fin.Iio_last_eq_map, C]
    exact mass_map Fin.castSuccEmb (by simp [pathGraph_adj]) x univ
  have hright : mass (pathGraph (n + 2)) x right = C (pathGraph (n + 1)) x := by
    dsimp only [right]
    rw [Fin.Ioi_zero_eq_map, C]
    apply mass_map
    intro a b
    simp [pathGraph_adj, Fin.coe_succEmb]
  have hmap : left ∩ right = univ.map middle := by
    ext i
    simp only [left, right, middle, mem_inter, mem_Iio, mem_Ioi, mem_map, mem_univ, true_and,
      Fin.lt_def, Fin.val_last, Fin.val_zero, Fin.ext_iff, Function.Embedding.trans_apply,
      Fin.coe_castSuccEmb, Fin.coe_succEmb, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨hlt, hpos⟩
      exact ⟨⟨i.val - 1, by omega⟩, by dsimp; omega⟩
    · rintro ⟨j, hj⟩
      have hjlt := j.isLt
      omega
  have hmiddle : mass (pathGraph (n + 2)) x (left ∩ right) = C (pathGraph n) x := by
    rw [hmap, C]
    apply mass_map
    intro a b
    change (pathGraph (n + 2)).Adj (Fin.castSucc a.succ) (Fin.castSucc b.succ) ↔ _
    simp [pathGraph_adj]
  let remainder := (univ : Finset (Fin (n + 2))).powerset \ (left.powerset ∪ right.powerset)
  have hterm : ∑ s ∈ remainder, term (pathGraph (n + 2)) x s = x ^ (n + 2) := by
    have hlast_not_left : Fin.last (n + 1) ∉ left := notMem_Iio_self
    have hzero_not_right : (0 : Fin (n + 2)) ∉ right := by simp [right]
    have hfull : (univ : Finset (Fin (n + 2))) ∈ remainder := by
      simp only [remainder, mem_sdiff, mem_powerset, mem_union, not_or, subset_rfl, true_and]
      exact ⟨fun h => hlast_not_left (h (mem_univ _)),
        fun h => hzero_not_right (h (mem_univ _))⟩
    rw [sum_eq_single_of_mem univ hfull, path_term_univ]
    intro s hs hne
    have hsides : ¬s ⊆ left ∧ ¬s ⊆ right := by
      simpa only [remainder, mem_sdiff, mem_union, mem_powerset, not_or] using
        (mem_sdiff.mp hs).2
    have hlast : Fin.last (n + 1) ∈ s := by
      by_contra hnot
      apply hsides.1
      intro i hi
      have hne' : i ≠ Fin.last (n + 1) := fun heq => hnot (heq ▸ hi)
      have hneval : i.val ≠ n + 1 := fun heq => hne' (Fin.ext heq)
      exact mem_Iio.mpr (show i.val < n + 1 by omega)
    have hzero : (0 : Fin (n + 2)) ∈ s := by
      by_contra hnot
      apply hsides.2
      intro i hi
      exact mem_Ioi.mpr (Fin.pos_iff_ne_zero.mpr (fun heq => hnot (heq ▸ hi)))
    rw [term, ite_eq_right (fun h => hne (path_connected_spanning h hzero hlast))]
  have hunion := sum_union_inter (s₁ := left.powerset) (s₂ := right.powerset)
    (f := term (pathGraph (n + 2)) x)
  have hsplit := sum_sdiff (f := term (pathGraph (n + 2)) x)
    (show left.powerset ∪ right.powerset ⊆ univ.powerset from
      union_subset (powerset_mono.mpr (subset_univ _)) (powerset_mono.mpr (subset_univ _)))
  have hinter : (left ∩ right).powerset = left.powerset ∩ right.powerset := by
    ext s
    simp [mem_powerset, subset_inter_iff]
  rw [← hmiddle, ← congrArg₂ (· + ·) hleft hright, C]
  unfold mass
  rw [hinter, ← hunion, ← hsplit]
  change _ + _ + _ - (_ + _) = _
  convert hterm using 1
  ring

theorem path_edges (n : ℕ) : Nat.card (pathGraph (n + 1)).edgeSet = n := by
  have h := (isTree_pathGraph_add_one n).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact Nat.add_right_cancel h

end Crossings
