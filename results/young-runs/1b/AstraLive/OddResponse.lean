import AstraLive.OddPlaneWave

/- Adapted to the H kernel from 1a. -/
namespace YoungRuns
noncomputable section

/-- A pointwise eigenvalue equation with a specified residual. Summability
is part of the statement because plane waves need not lie in ℓ². -/
structure Response (t l : ℂ) (f e : FieldQ) : Prop where
  summable : SummableRow t f
  action : ∀ i j, fieldAction t f i j = l * f i j + e i j

namespace Response
variable {t l : ℂ} {f e g h : FieldQ}

theorem add (hf : Response t l f e) (hg : Response t l g h) :
    Response t l (f+g) (e+h) := by
  constructor
  · intro i j
    simp only [Pi.add_apply, mul_add]
    exact (hf.summable i j).add (hg.summable i j)
  · intro i j
    have he := hf.action i j
    have hh := hg.action i j
    unfold fieldAction at he hh ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
      (hf.summable i j).tsum_add (hg.summable i j)]
    linear_combination he + hh

theorem scale (c : ℂ) (hf : Response t l f e) :
    Response t l (c • f) (c • e) := by
  constructor
  · intro i j
    apply ((hf.summable i j).mul_left c).congr
    intro n
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro i j
    have he := hf.action i j
    unfold fieldAction at he ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum,
      tsum_mul_left]
    linear_combination c * he

theorem sub (hf : Response t l f e) (hg : Response t l g h) :
    Response t l (f-g) (e-h) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem basic {x y z : ℂ} (p : PlaneConditions t x y z) (hl : symbol t x y z = l) :
    Response t l (plane x z) (defectI t y z + defectJ t x z) := by
  refine ⟨plane_summable p.east z, ?_⟩
  intro i j
  rw [plane_action p, hl, add_assoc]
  rfl

end Response
end
end YoungRuns
