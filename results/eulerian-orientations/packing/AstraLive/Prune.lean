import AstraLive.Multiplicity

noncomputable section
open scoped Classical
open CircuitPorts PortSpectrum Finset
namespace PortLink
variable {V : Type} [Fintype V] {r : ℕ}

def kept (e : Pairing (Port V r)) (U : Finset V) :=
  univ.filter fun p => p.1 ∈ U ∧ (e.mate p).1 ∈ U

def inclusion (e : Pairing (Port V r)) (U : Finset V) : ↥(kept e U) ↪ Port V r :=
  ⟨Subtype.val,Subtype.val_injective⟩

theorem site_pos {e : Pairing (Port V r)} {c : Port V r → Bool}
    (h : Single e c) : 0 < (verts c).card := by
  obtain ⟨⟨i,j⟩,hx⟩ := h.2.1
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j,hx⟩⟩

theorem stock_all (e : Pairing (Port V r)) (U : Finset V) (B : ℕ) (z : ℝ) :
    stock e U 0 B z = ∑ c ∈ singles e U B, z ^ (verts c).card := by
  unfold stock
  rw [filter_true_of_mem (fun _ hc => site_pos (mem_filter.mp hc).2.1)]

theorem stock_mono (e : Pairing (Port V r)) (U D : Finset V)
    (h : U ⊆ D) (L B : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    stock e U L B z ≤ stock e D L B z := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg hz _)
  intro c hc
  obtain ⟨hs,hl⟩ := mem_filter.mp hc
  obtain ⟨hu,hc,hv,hb⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hc,Subset.trans hv h,hb⟩,hl⟩

theorem erase_verts {V : Type} (s U : Finset V) (i : V) :
    s ⊆ U.erase i ↔ s ⊆ U ∧ i ∉ s := by
  constructor
  · intro h
    constructor
    · intro x hx
      exact (Finset.mem_erase.mp (h hx)).2
    · intro hi
      exact (Finset.mem_erase.mp (h hi)).1 rfl
  · intro h x hx
    refine Finset.mem_erase.mpr ⟨?_, h.1 hx⟩
    intro hxi
    exact h.2 (hxi ▸ hx)

theorem prune (e : Pairing (Port V r)) (F : Finset V) (B : ℕ)
    (z δ : ℝ) (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    ∃ U : Finset V, U ⊆ Fᶜ ∧
      (Uᶜ.card : ℝ) * δ + stock e U 0 B z ≤ (F.card : ℝ) * δ + stock e univ 0 B z ∧
      ∀ i, loadAt e U B z i ≤ δ := by
  let cost := fun U : Finset V => (Uᶜ.card : ℝ) * δ + stock e U 0 B z
  have aux (S : Finset V) :
      ∃ U : Finset V, U ⊆ S ∧ cost U ≤ cost S ∧ ∀ i, loadAt e U B z i ≤ δ := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases h : ∀ i, loadAt e S B z i ≤ δ
      · exact ⟨S,Subset.rfl,le_rfl,h⟩
      push Not at h
      obtain ⟨i,hi⟩ := h
      have im : i ∈ S := by
        by_contra hnot
        have he : (singles e S B).filter (fun c => i ∈ verts c) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro c hc
          obtain ⟨hs,hm⟩ := mem_filter.mp hc
          exact hnot ((mem_filter.mp hs).2.2.1 hm)
        unfold loadAt at hi
        rw [he,sum_empty] at hi
        exact (not_lt_of_ge hδ) hi
      obtain ⟨U,hU,hle,hl⟩ := ih _ (erase_ssubset im)
      refine ⟨U,Subset.trans hU (erase_subset _ _),hle.trans ?_,hl⟩
      have split : loadAt e S B z i + stock e (S.erase i) 0 B z = stock e S 0 B z := by
        have same : singles e (S.erase i) B =
            (singles e S B).filter (fun c => i ∉ verts c) := by
          ext c
          simp only [singles,mem_filter,erase_verts]
          tauto
        rw [stock_all,stock_all,same]
        exact sum_filter_add_sum_filter_not (singles e S B) (fun c => i ∈ verts c) _
      have eq : (S.erase i)ᶜ = insert i Sᶜ := by
        ext j
        simp
      unfold cost
      rw [eq,card_insert_of_notMem (by simpa using im),Nat.cast_add,Nat.cast_one]
      linarith
  obtain ⟨U,hU,hle,hl⟩ := aux Fᶜ
  refine ⟨U,hU,hle.trans ?_,hl⟩
  unfold cost
  rw [compl_compl]
  exact add_le_add_right (stock_mono e _ _ (subset_univ _) 0 B z hz) _

theorem retained (e : Pairing (Port V r)) (U : Finset V) :
    Fintype.card V * (2*r) ≤ (kept e U).card + 2 * Uᶜ.card * (2*r) ∧
    (∀ p, site (inclusion e U) p ∈ U) ∧
    ∃ g : Equiv.Perm ↥(kept e U), ∀ p,
      inclusion e U (g p) = e.mate (inclusion e U p) := by
  let A := (Uᶜ ×ˢ (univ : Finset (Slot r)))
  have cover : univ ⊆ kept e U ∪ (A ∪ A.image e.mate) := by
    intro p _
    by_cases hp : p.1 ∈ U
    · by_cases ht : (e.mate p).1 ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hp,ht⟩)
      · exact mem_union_right _ (mem_union_right _
          (mem_image.mpr ⟨e.mate p,mem_product.mpr ⟨mem_compl.mpr ht,mem_univ _⟩,e.inv _⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_compl.mpr hp,mem_univ _⟩))
  refine ⟨?_,fun p => (mem_filter.mp p.property).2.1,?_⟩
  · have h := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _)) _))
    simpa only [A,card_univ,Port,Fintype.card_prod,Slot,Fintype.card_fin,
      card_product,two_mul,add_mul] using h
  · let s : ↥(kept e U) → ↥(kept e U) := fun p => ⟨e.mate p.val,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp p.property).2.2,by
        rw [e.inv]; exact (mem_filter.mp p.property).2.1⟩⟩
    have hi : Function.Involutive s := fun p => Subtype.ext (e.inv p.val)
    exact ⟨⟨s,s,hi,hi⟩,fun _ => rfl⟩

end PortLink
