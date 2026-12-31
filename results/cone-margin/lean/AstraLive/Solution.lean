import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

theorem AstraLive.zeroExcluded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : Set E) (hK : IsClosed K) (hL : IsClosed L)
    (k0 : (0 : E) ∈ K) (l0 : (0 : E) ∈ L)
    (kc : Convex ℝ K) (lc : Convex ℝ L)
    (ks : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ls : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ L, a • x ∈ L)
    (d : ℝ) (hd : 0 < d)
    (sep : ∀ u ∈ K ∪ L, ‖u‖ = 1 → ∀ v ∈ K ∪ L, ‖v‖ = 1 → d ≤ ‖u + v‖) :
    (0 : E) ∉ convexHull ℝ {u : E | u ∈ K ∪ L ∧ ‖u‖ = 1} := by
  have scale : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ K ∪ L, a • x ∈ K ∪ L := by
    intro a ha x hx
    rcases hx with hk | hl
    · exact Or.inl (ks a ha x hk)
    · exact Or.inr (ls a ha x hl)
  -- A cancelling pair in the union would normalize to antipodal unit vectors.
  have cancel : ∀ x ∈ K ∪ L, ∀ y ∈ K ∪ L, x + y = 0 → x = 0 ∧ y = 0 := by
    intro x hx y hy hxy
    have hyx : y = -x := add_left_cancel (hxy.trans (add_neg_cancel x).symm)
    subst y
    by_cases hx0 : x = 0
    · simp [hx0]
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hi : 0 < ‖x‖⁻¹ := inv_pos.mpr hr
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, inv_mul_cancel₀ hr.ne']
    have hv : ‖‖x‖⁻¹ • (-x)‖ = 1 := by rw [smul_neg, norm_neg, hu]
    have hbad := sep _ (scale _ hi.le _ hx) hu _ (scale _ hi.le _ hy) hv
    rw [smul_neg, add_neg_cancel, norm_zero] at hbad
    exact (hd.not_ge hbad).elim
  -- The nonzero sums form a convex set even if either cone is trivial.
  let T : Set E := {z | z ≠ 0 ∧ ∃ k ∈ K, ∃ l ∈ L, z = k + l}
  have hsub : {u : E | u ∈ K ∪ L ∧ ‖u‖ = 1} ⊆ T := by
    intro u hu
    obtain ⟨hum, hun⟩ := hu
    have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hun]; exact zero_lt_one)
    rcases hum with hk | hl
    · exact ⟨hu0, u, hk, 0, l0, (add_zero u).symm⟩
    · exact ⟨hu0, 0, k0, u, hl, (zero_add u).symm⟩
  have hconv : Convex ℝ T := by
    rw [convex_iff_forall_pos]
    intro x hx y hy a b ha hb hab
    obtain ⟨hx0, k, hk, l, hl, rfl⟩ := hx
    obtain ⟨_, m, hm, n, hn, rfl⟩ := hy
    have hkm := kc hk hm ha.le hb.le hab
    have hln := lc hl hn ha.le hb.le hab
    have he : a • (k + l) + b • (m + n) = (a • k + b • m) + (a • l + b • n) := by
      rw [smul_add, smul_add, add_add_add_comm]
    refine ⟨?_, _, hkm, _, hln, he⟩
    intro hz
    obtain ⟨h₁, h₂⟩ := cancel _ (Or.inl hkm) _ (Or.inr hln) (he.symm.trans hz)
    have hak := (cancel _ (Or.inl (ks a ha.le k hk)) _ (Or.inl (ks b hb.le m hm)) h₁).1
    have hal := (cancel _ (Or.inr (ls a ha.le l hl)) _ (Or.inr (ls b hb.le n hn)) h₂).1
    exact smul_ne_zero ha.ne' hx0 (by rw [smul_add, hak, hal, add_zero])
  intro hz
  obtain ⟨hne, _⟩ := convexHull_min hsub hconv hz
  exact hne rfl


theorem AstraLive.polarBallOfHull
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : Set E) (hK : IsClosed K) (hL : IsClosed L)
    (k0 : (0 : E) ∈ K) (l0 : (0 : E) ∈ L)
    (kc : Convex ℝ K) (lc : Convex ℝ L)
    (ks : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ls : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ L, a • x ∈ L)
    (hne : (0 : E) ∉ convexHull ℝ {u : E | u ∈ K ∪ L ∧ ‖u‖ = 1}) :
    ∃ p : E, ‖p‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q : E, ‖q - p‖ < r → ∀ x ∈ convexHull ℝ (K ∪ L), inner ℝ q x ≤ 0 := by
  let U := {u : E | u ∈ K ∪ L ∧ ‖u‖ = 1}
  have unit (v : E) (hv : v ≠ 0) : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
  have hball : ∃ p : E, ‖p‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q : E, ‖q - p‖ < r → ∀ u ∈ U, inner ℝ q u ≤ 0 := by
    by_cases hU : U.Nonempty
    · have hcompact : IsCompact U := by
        have heq : U = (K ∪ L) ∩ Metric.sphere (0 : E) 1 := by
          ext u
          change (u ∈ K ∪ L ∧ ‖u‖ = 1) ↔ (u ∈ K ∪ L ∧ u ∈ Metric.sphere (0 : E) 1)
          rw [Metric.mem_sphere, dist_zero_right]
        rw [heq]
        exact (isCompact_sphere (0 : E) 1).inter_left (hK.union hL)
      -- Carathéodory bounds the number of points in a convex combination.
      -- For each possible size, the weights and points vary over a compact space.
      have hHull : IsCompact (convexHull ℝ U) := by
        letI : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
        let F (n : ℕ) (a : Convexity.StdSimplex ℝ (Fin n) × (Fin n → U)) : E :=
          ∑ j, a.1.weights j • (a.2 j : E)
        have heq : convexHull ℝ U =
            ⋃ n ∈ Finset.range (Module.finrank ℝ E + 2), Set.range (F n) := by
          apply Set.Subset.antisymm
          · intro x hx
            obtain ⟨ι, fι, z, w, hz, hi, hw, hsum, hxw⟩ :=
              eq_pos_convex_span_of_mem_convexHull hx
            have hcard : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
              hi.card_le_finrank_succ.trans
                (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
            refine Set.mem_iUnion₂.mpr ⟨Fintype.card ι,
              Finset.mem_range.mpr (Nat.lt_succ_of_le hcard), ?_⟩
            let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
            have hw' : (fun j => w (e j)) ∈ Set.range
                (fun t : Convexity.StdSimplex ℝ (Fin (Fintype.card ι)) =>
                  (fun j => t.weights j)) := by
              rw [Convexity.StdSimplex.range_toFun_comp_weights]
              exact ⟨Set.mem_iInter.mpr (fun j => (hw (e j)).le),
                (e.sum_comp w).trans hsum⟩
            obtain ⟨t, ht⟩ := hw'
            refine ⟨⟨t, fun j => ⟨z (e j), hz ⟨e j, rfl⟩⟩⟩, ?_⟩
            change ∑ j, t.weights j • z (e j) = x
            have ht' (j) : t.weights j = w (e j) := congrFun ht j
            simp_rw [ht']
            exact (e.sum_comp (fun i => w i • z i)).trans hxw
          · intro x hx
            obtain ⟨n, _, ⟨⟨t, z⟩, rfl⟩⟩ := Set.mem_iUnion₂.mp hx
            exact mem_convexHull_of_exists_fintype (fun j => t.weights j)
              (fun j => (z j : E)) t.weights_nonneg t.total_of_fintype
              (fun j => (z j).property) rfl
        rw [heq]
        apply Finset.isCompact_biUnion
        intro n _
        apply isCompact_range
        unfold F
        fun_prop
      obtain ⟨u₀, hu₀⟩ := hU
      have hnonempty : (convexHull ℝ U).Nonempty := ⟨u₀, subset_convexHull ℝ U hu₀⟩
      obtain ⟨z, hz, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
        hnonempty hHull.isComplete (convex_convexHull ℝ U) (0 : E)
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact hne hz
      have hpos := norm_pos_iff.mpr hz0
      let p := -((‖z‖⁻¹ : ℝ) • z)
      refine ⟨p, (norm_neg _).trans (unit z hz0), ‖z‖, hpos, ?_⟩
      intro q hq u hu
      have hproj := (norm_eq_iInf_iff_real_inner_le_zero (u := (0 : E))
        (convex_convexHull ℝ U) hz).mp hmin u (subset_convexHull ℝ U hu)
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_mul_norm] at hproj
      have hpu : inner ℝ p u ≤ -‖z‖ := by
        unfold p
        rw [inner_neg_left, real_inner_smul_left, neg_le_neg_iff]
        calc
          ‖z‖ = ‖z‖⁻¹ * (‖z‖ * ‖z‖) := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
          _ ≤ ‖z‖⁻¹ * inner ℝ z u :=
            mul_le_mul_of_nonneg_left (by linarith only [hproj]) (inv_nonneg.mpr hpos.le)
      have hcs := real_inner_le_norm (q - p) u
      have hu1 : ‖u‖ = 1 := hu.2
      rw [inner_sub_left, hu1, mul_one] at hcs
      linarith only [hpu, hq, hcs]
    · obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨(‖v‖⁻¹ : ℝ) • v, unit v hv, 1, zero_lt_one,
        fun _ _ u hu => (hU ⟨u, hu⟩).elim⟩
  obtain ⟨p, hp, r, hr, hpolar⟩ := hball
  refine ⟨p, hp, r, hr, ?_⟩
  intro q hq
  have hc : Convex ℝ {x : E | inner ℝ q x ≤ 0} :=
    convex_halfSpace_le (innerₗ E q).isLinear (0 : ℝ)
  have hsub : K ∪ L ⊆ {x : E | inner ℝ q x ≤ 0} := by
    intro x hx
    change inner ℝ q x ≤ 0
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx0)
    have hxU : (‖x‖⁻¹ : ℝ) • x ∈ U := by
      refine ⟨?_, unit x hx0⟩
      rcases hx with hx | hx
      · exact Or.inl (ks _ hxpos.le x hx)
      · exact Or.inr (ls _ hxpos.le x hx)
    have hxq := hpolar q hq _ hxU
    rw [real_inner_smul_right] at hxq
    exact le_of_not_gt fun h => (not_lt_of_ge hxq) (mul_pos hxpos h)
  intro x hx
  exact convexHull_min hsub hc hx

theorem AstraLive.commonPolarBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K L : Set E) (hK : IsClosed K) (hL : IsClosed L)
    (k0 : (0 : E) ∈ K) (l0 : (0 : E) ∈ L)
    (kc : Convex ℝ K) (lc : Convex ℝ L)
    (ks : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ K, a • x ∈ K)
    (ls : ∀ (a : ℝ), 0 ≤ a → ∀ x ∈ L, a • x ∈ L)
    (d : ℝ) (hd : 0 < d)
    (sep : ∀ u ∈ K ∪ L, ‖u‖ = 1 → ∀ v ∈ K ∪ L, ‖v‖ = 1 → d ≤ ‖u + v‖) :
    ∃ p : E, ‖p‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q : E, ‖q - p‖ < r → ∀ x ∈ convexHull ℝ (K ∪ L), inner ℝ q x ≤ 0 := by
  exact AstraLive.polarBallOfHull K L hK hL k0 l0 kc lc ks ls
    (AstraLive.zeroExcluded K L hK hL k0 l0 kc lc ks ls d hd sep)
