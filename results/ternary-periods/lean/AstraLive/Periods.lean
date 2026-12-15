import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

namespace Nussbaum
variable {G : Type} [AddCommGroup G] [Fintype G]
def Full (D : Set G) (H : AddSubgroup G) : Set G := {d | ∀ x ∈ H, d + x ∈ D}
def Period (D : Set G) : AddSubgroup G where
  carrier := {x | ∀ y, y + x ∈ D ↔ y ∈ D}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb y
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha y
    simpa using (ha (y + -a)).symm

/-- Maximize the set of full cosets. In each remaining partial coset,
translation into itself forces a period of the original relation. -/
theorem select_group (D : Set G)
    (hex : ∃ L : AddSubgroup G, Period D < L ∧ (L : Set G) ⊆ D) :
    ∃ H : AddSubgroup G, Period D < H ∧ (H : Set G) ⊆ D ∧
    Period (Full D H) = H ∧
    ∀ d a : G, a ∈ H → (∃ x ∈ H, d + x ∈ D) → d ∉ Full D H →
        (∀ x ∈ H, d + x ∈ D → d + x + a ∈ D) → a ∈ Period D := by
  classical
  let pts (K : AddSubgroup G) : Finset G :=
    Finset.univ.filter fun x => x ∈ Full D K
  have mem_pts (K : AddSubgroup G) (x : G) : x ∈ pts K ↔ x ∈ Full D K := by
    simp [pts]
  -- Maximize the cardinality of the full set among eligible subgroups.
  let candidates : Finset (Finset G) :=
    (Finset.univ : Finset G).powerset.filter fun s =>
      ∃ K : AddSubgroup G, Period D < K ∧ (K : Set G) ⊆ D ∧ pts K = s
  have candidate (K : AddSubgroup G) (ht : Period D < K)
      (hD : (K : Set G) ⊆ D) : pts K ∈ candidates := by
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), K, ht, hD, rfl⟩
  obtain ⟨J, hTJ, hJD⟩ := hex
  obtain ⟨s, hs, hmax⟩ :=
    Finset.exists_max_image candidates Finset.card ⟨pts J, candidate J hTJ hJD⟩
  obtain ⟨L, hTL, hLD, rfl⟩ := (Finset.mem_filter.mp hs).2
  have full_sub (K : AddSubgroup G) : Full D K ⊆ D := by
    intro x hx
    simpa only [add_zero] using hx 0 K.zero_mem
  let H := Period (Full D L)
  have hLH : L ≤ H := by
    intro t ht y
    constructor
    · intro hy x hx
      have h := hy (x - t) (L.sub_mem hx ht)
      rwa [add_assoc, add_comm t (x - t), sub_add_cancel] at h
    · intro hy x hx
      rw [add_assoc]
      exact hy (t + x) (L.add_mem ht hx)
  have hTH : Period D < H := lt_of_lt_of_le hTL hLH
  have hHD : (H : Set G) ⊆ D := by
    have h0 : (0 : G) ∈ Full D L := by
      intro t ht
      simpa only [zero_add] using hLD ht
    intro t ht
    simpa only [zero_add] using full_sub L ((ht 0).mpr h0)
  have hfull : Full D H = Full D L := by
    apply Set.Subset.antisymm
    · intro y hy t ht
      exact hy t (hLH ht)
    · intro y hy t ht
      exact full_sub L ((ht y).mpr hy)
  refine ⟨H, hTH, hHD, congrArg Period hfull, ?_⟩
  intro d a ha hd hpartial hstep
  -- Translation by a permutes the finite set of witnesses in the coset.
  let B : Set G := {x | x ∈ H ∧ d + x ∈ D}
  have haB : a ∈ Period B := by
    have hmaps (x : G) (hx : x ∈ B) : x + a ∈ B := by
      refine ⟨H.add_mem hx.1 ha, ?_⟩
      rw [← add_assoc]
      exact hstep x hx.1 hx.2
    let f : B → B := fun x => ⟨x.val + a, hmaps x.val x.property⟩
    have hi : Function.Injective f := by
      intro x y h
      have hv : x.val + a = y.val + a := congrArg Subtype.val h
      exact Subtype.ext (add_right_cancel hv)
    have hf : Function.Surjective f := Finite.surjective_of_injective hi
    intro x
    refine ⟨?_, hmaps x⟩
    intro hx
    obtain ⟨y, he⟩ := hf ⟨x + a, hx⟩
    have hv : y.val + a = x + a := congrArg Subtype.val he
    have hy : y.val = x := add_right_cancel hv
    rw [← hy]
    exact y.property
  let M := H ⊓ Period B
  have hTM : Period D ≤ M := by
    intro t ht
    have htH : t ∈ H := hTH.le ht
    refine ⟨htH, ?_⟩
    intro x
    change (x + t ∈ H ∧ d + (x + t) ∈ D) ↔ (x ∈ H ∧ d + x ∈ D)
    rw [← add_assoc d x t, ht (d + x)]
    constructor
    · rintro ⟨hx, hdx⟩
      exact ⟨by simpa using H.sub_mem hx htH, hdx⟩
    · rintro ⟨hx, hdx⟩
      exact ⟨H.add_mem hx htH, hdx⟩
  by_contra haT
  have haM : a ∈ M := ⟨ha, haB⟩
  have hlt : Period D < M :=
    lt_of_le_not_ge hTM (fun h => haT (h haM))
  have hMH : M ≤ H := inf_le_left
  have hMD : (M : Set G) ⊆ D := by
    intro x hx
    exact hHD (hMH hx)
  -- Maximality forces equality because M is contained in H.
  have hsub : pts L ⊆ pts M := by
    intro y hy
    apply (mem_pts M y).mpr
    intro t ht
    have htH : t ∈ H := hMH ht
    exact full_sub L ((htH y).mpr ((mem_pts L y).mp hy))
  have heq : pts L = pts M :=
    Finset.eq_of_subset_of_card_le hsub (hmax (pts M) (candidate M hlt hMD))
  obtain ⟨x, hx, hdx⟩ := hd
  have hdxM : d + x ∈ Full D M := by
    intro t ht
    have htB : t ∈ Period B := (inf_le_right : M ≤ Period B) ht
    have hb : x + t ∈ B := (htB x).mpr ⟨hx, hdx⟩
    rw [add_assoc]
    exact hb.2
  apply hpartial
  rw [hfull]
  apply (hx d).mp
  apply (mem_pts L (d + x)).mp
  rw [heq]
  exact (mem_pts M (d + x)).mpr hdxM
end Nussbaum
