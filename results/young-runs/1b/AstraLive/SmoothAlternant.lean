import AstraLive.RadialParity

/-! On the sum-zero plane the three reflection walls are lines.
Successive smooth division works with values in any complex Banach space. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def divWall (b : ℝ) (F : ℝ × ℝ × ℝ → E) (p : ℝ × ℝ × ℝ) :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ F
    (p.1,p.2.1,b*p.2.1 + t*(p.2.2-b*p.2.1)) (0,0,1)

def ZeroOnWall (b : ℝ) (F : ℝ × ℝ × ℝ → E) : Prop := ∀ s x, F (s,x,b*x) = 0

variable {F : ℝ × ℝ × ℝ → E} {b c : ℝ}

omit [CompleteSpace E] in
theorem smooth_divWall (h : ContDiff ℝ ∞ F) (b : ℝ) :
    ContDiff ℝ ∞ (divWall b F) := by
  have hd := (contDiff_infty_iff_fderiv.mp h).2
  unfold divWall
  apply smooth_integrate_unit
  unfold Function.uncurry
  fun_prop

theorem ZeroOnWall.factor (hb : ZeroOnWall b F) (h : ContDiff ℝ ∞ F) (s x y : ℝ) :
    F (s,x,y) = (y-b*x) • divWall b F (s,x,y) := by
  have hh := contDiff_infty_iff_fderiv.mp h
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => F (s,x,b*x + u*(y-b*x)))
      ((y-b*x) • fderiv ℝ F (s,x,b*x + t*(y-b*x)) (0,0,1)) t := by
    have hu : HasDerivAt (fun u : ℝ => (s,x,b*x + u*(y-b*x))) (0,0,y-b*x) t := by
      simpa using (hasDerivAt_const t s).prodMk ((hasDerivAt_const t x).prodMk
        (((hasDerivAt_id' t).mul_const (y-b*x)).const_add (b*x)))
    have he : ((0 : ℝ),(0 : ℝ),y-b*x) = (y-b*x) • ((0 : ℝ),(0 : ℝ),(1 : ℝ)) := by simp
    rw [← map_smul, ← he]
    exact (hh.1 _).hasFDerivAt.comp_hasDerivAt t hu
  have hc := hh.2.continuous
  have hcont : Continuous (fun t : ℝ =>
      (y-b*x) • fderiv ℝ F (s,x,b*x + t*(y-b*x)) (0,0,1)) := by fun_prop
  unfold divWall
  dsimp only
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hcont.intervalIntegrable _ _), one_mul, zero_mul, add_zero, hb,
    sub_zero, add_sub_cancel]

theorem ZeroOnWall.preserve (hb : ZeroOnWall b F) (hc : ZeroOnWall c F)
    (h : ContDiff ℝ ∞ F) (he : c ≠ b) : ZeroOnWall c (divWall b F) := by
  intro s x
  have hd := (smooth_divWall h b).continuous
  refine cancel_parameter (f := fun u => divWall b F (s,u,c*u))
    (g := fun _ => 0) (by fun_prop) continuous_const ?_ x
  intro u
  have hz := hb.factor h s u (c*u)
  rw [hc, ← sub_mul, mul_smul, eq_comm, smul_eq_zero, or_iff_right (sub_ne_zero.mpr he)] at hz
  rw [smul_zero]
  exact hz

/-- The signed Vandermonde divided by −2. The complex alternant in
the original wave normalization is i times this polynomial. -/
def wallProduct (x y : ℝ) := (y-x) * (y+2*x) * (y+x/2)

theorem wallProduct_delta (x y : ℝ) :
    wallProduct x y = -(x-y)*(x-(-x-y))*(y-(-x-y))/2 := by
  unfold wallProduct
  ring

structure WallZeros (F : ℝ × ℝ × ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ F
  first : ZeroOnWall 1 F
  second : ZeroOnWall (-2) F
  third : ZeroOnWall (-1/2) F

def quotientWalls (F : ℝ × ℝ × ℝ → E) := divWall (-1/2) (divWall (-2) (divWall 1 F))

omit [CompleteSpace E] in
theorem WallZeros.smooth_quotient (h : WallZeros F) : ContDiff ℝ ∞ (quotientWalls F) :=
  smooth_divWall (smooth_divWall (smooth_divWall h.smooth 1) (-2)) (-1/2)

theorem WallZeros.factor (h : WallZeros F) (s x y : ℝ) :
    F (s,x,y) = wallProduct x y • quotientWalls F (s,x,y) := by
  have h₁ := smooth_divWall h.smooth 1
  have h₂ := h.first.preserve h.second h.smooth (by norm_num)
  have h₃ := h.first.preserve h.third h.smooth (by norm_num)
  have h₄ := h₂.preserve h₃ h₁ (by norm_num)
  rw [h.first.factor h.smooth, h₂.factor h₁, h₄.factor (smooth_divWall h₁ (-2)),
    ← mul_smul, ← mul_smul]
  unfold quotientWalls wallProduct
  congr 1
  ring

end YoungRuns
