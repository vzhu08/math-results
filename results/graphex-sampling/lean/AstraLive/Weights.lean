import AstraLive.Discrete
import AstraLive.Transfer
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
open Filter Topology
namespace VertexSample

theorem weights_law (w : Graph → ℝ) (hw : ∀ G, 0 ≤ w G)
    (hs : HasSum w 1) (he : ∀ G : Graph, ∅ ∈ G → w G = 0) :
    Law (expectation w) := by
  have summ {f : Obs} (hf : Bdd f) : Summable (fun G => w G * f G) := by
    obtain ⟨C, hC⟩ := hf.2
    refine Summable.of_norm_bounded (hs.summable.mul_right C) ?_
    intro G
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw G)]
    exact mul_le_mul_of_nonneg_left (hC G) (hw G)
  constructor
  · intro c
    simp only [expectation, tsum_mul_right, hs.tsum_eq, one_mul]
  · intro f g k hf hg hh c h
    have hh' := (summ hh).mul_left c
    unfold expectation
    rw [← tsum_mul_left, ← (summ hg).tsum_add hh']
    apply (summ hf).tsum_le_tsum _ ((summ hg).add hh')
    intro G
    by_cases hz : ∅ ∈ G
    · simp [he G hz]
    · simpa only [mul_add, mul_left_comm (w G) c] using
        mul_le_mul_of_nonneg_left (h G hz) (hw G)
  · intro ε hε
    obtain ⟨s,hs'⟩ := (hs.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))).exists
    let m := s.sup (fun G => (verts G).card)
    have ht := summ (TransferAux.tail_bdd m)
    have hle := (hs.summable.sub ht).sum_le_tsum s (fun G _ => by
      apply sub_nonneg.mpr
      exact mul_le_of_le_one_right (hw G) ((abs_le.mp ((tail_test m).2 G)).2))
    rw [hs.summable.tsum_sub ht, hs.tsum_eq] at hle
    have eq : ∑ G ∈ s, (w G - w G * tail m G) = ∑ G ∈ s, w G := by
      apply Finset.sum_congr rfl
      intro G hG
      have hG' : (verts G).card ≤ m := Finset.le_sup (f := fun H => (verts H).card) hG
      simp [tail, not_lt.mpr hG']
    rw [eq] at hle
    change 1 - ε < ∑ G ∈ s, w G at hs'
    refine ⟨m, ?_⟩
    unfold expectation
    linarith

end VertexSample
