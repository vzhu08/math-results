import AstraLive.YoungRuns1a.GModeValues

/-! The exponential weight and its reciprocal cancel before the outer
limit. The inner limit is in the norm of the weighted lattice space. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open Filter Topology

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def Limit (f : ℝ → E) (v : E) :=
  Tendsto (fun x : ℝ => (offset x^3)⁻¹ • f x) (𝓝[≠] 0) (𝓝 v)

variable {f g : ℝ → E} {v w : E}

theorem Limit.map (h : Limit f v) (L : E →L[ℂ] F) :
    Limit (fun x => L (f x)) (L v) := by
  have hh := (L.continuous.tendsto _).comp h
  exact hh.congr' (Eventually.of_forall fun x => L.map_smul _ _)

theorem Limit.congr (h : Limit f v) (e : f =ᶠ[𝓝[≠] 0] g) : Limit g v :=
  Tendsto.congr' (e.mono fun x h => congrArg (fun u => (offset x^3)⁻¹ • u) h) h

theorem Limit.unique (h : Limit f v) (k : Limit f w) : v = w :=
  tendsto_nhds_unique h k

end

def atCell (p : Point) := lp.evalCLM ℂ (fun _ : Point => ℂ) 2 p

theorem Limit.entry {f : ℝ → Lattice} {v : Lattice} (h : Limit f v) (p : Point) :
    Limit (fun x => (f x).val p) (v.val p) := h.map (atCell p)

theorem Limit.angular {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Local → E} (hc : Continuous F) {f : ℝ → E}
    (he : ∀ᶠ x in 𝓝[≠] (0:ℝ), f x = (x:ℂ)^3 • F (joint x)) :
    Limit f (cubicRate⁻¹ • F 0) := by
  have h := ((offset_rate.pow 3).inv₀ cubicRate_ne).smul ((hc.tendsto 0).comp joint_limit)
  refine h.congr' ?_
  filter_upwards [he] with x hx
  rw [hx,smul_smul]
  simp only [Function.comp_apply,mul_pow,inv_pow,mul_inv_rev,inv_inv]

theorem Limit.add {f g : ℝ → Lattice} {v w : Lattice}
    (h : Limit f v) (k : Limit g w) : Limit (fun x => f x + g x) (v+w) :=
  (Tendsto.add h k).congr' (Eventually.of_forall fun _ => (smul_add _ _ _).symm)

def rightColumn (d : ℂ) (x : ℝ) := synth d rightModes (offset x)
def leftColumn (x : ℝ) := synth (3/4) leftModes (offset x)

theorem right_lift {d : ℂ} (hd : ‖d‖ ≤ 4/3) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), LiftQ d (rightColumn d x) (seq rightModes (offset x)) := by
  have hs : ‖d‖ * (1/2) < 1 := by linarith
  filter_upwards [offset_limit.eventually (fit_near describes_right hs)] with x hx
  exact synth_lift hx

def fixedVector := synth (4/3) fixedModes 1

theorem fixed_lift :
    LiftQ (4/3) fixedVector ((-1:ℂ) • restrictQ (nearKernel 0 adjustMass.val)) := by
  have hh : Fit (4/3) fixedModes 1 := by
    intro u hu
    simp only [fixedModes,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl <;> norm_num [Fits,norm_mul,rates_norm]
  have hs := synth_lift hh
  rw [seq_fixed,one_pow] at hs
  exact hs

theorem damp_fixed : damp fixedVector = -(nearKernel 0 adjustMass.val) := by
  apply lp.ext
  funext x
  by_cases hx : Quadrant x
  · obtain ⟨⟨i,j⟩,rfl⟩ : ∃ p, liftCell p = x := ⟨_,lift_lower hx⟩
    rw [damp_coord]
    simp only [liftCell,fixed_lift.inside,Pi.smul_apply,smul_eq_mul,lp.coeFn_neg,Pi.neg_apply,
      restrictQ,← mul_assoc,← mul_pow]
    norm_num
  · simp only [damp_off _ hx,lp.coeFn_neg,Pi.neg_apply,adjust_kernel_off hx,neg_zero]

def liftedError (S : Setup) := cubicRate⁻¹ • S.H.tail 0 + fixedVector

theorem damp_error (S : Setup) : damp (liftedError S) = (S.error cubicRate adjustMass).val := by
  rw [liftedError,map_add,map_smul,damp_fixed]
  rfl

theorem right_limit (S : Setup) : Limit (rightColumn (4/3)) (liftedError S) := by
  have h₁ : Limit (fun x => (x:ℂ)^3 • S.H.tail (joint x)) (cubicRate⁻¹ • S.H.tail 0) :=
    Limit.angular S.H.st.continuous (Eventually.of_forall fun _ => rfl)
  have h₂ : Limit (fun x => offset x ^ 3 • fixedVector) fixedVector := by
    refine (tendsto_const_nhds (x := fixedVector)).congr' ?_
    filter_upwards [offset_ne] with x hx
    exact (inv_smul_smul₀ (pow_ne_zero _ hx) _).symm
  refine (h₁.add h₂).congr ?_
  filter_upwards [cutRay_small S.box.pos,right_lift (d := 4/3) (by norm_num)] with x hx hk
  rw [seq_right] at hk
  have ht := S.H.ht 0 (by rw [norm_zero]; exact S.box.pos.le) _ hx
  rw [cutRay_vand] at ht
  refine LiftQ.unique (LiftQ.add ?_ ?_) hk
  · rw [← Complex.ofReal_pow,Complex.coe_smul]
    exact ⟨fun _ ho => ht.off ho,fun i j => by
      simpa only [pow_zero,one_mul,tilt,liftCell,joint] using! ht.coord (i,j)⟩
  · refine ⟨fun p hp => by simp [fixed_lift.outside p hp],?_⟩
    intro i j
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,fixed_lift.inside]
    ring

theorem unweighted_limit (S : Setup) :
    Limit (rightColumn 1) (S.error cubicRate adjustMass).val := by
  rw [← damp_error]
  refine ((right_limit S).map damp).congr ?_
  filter_upwards [right_lift (d := 4/3) (by norm_num),
    right_lift (d := 1) (by norm_num)] with x hx hy
  refine LiftQ.unique ⟨fun _ hp => damp_off _ hp,?_⟩ hy
  intro i j
  rw [show ((i,j) : Point) = liftCell (i,j) by rfl,damp_coord]
  simp only [liftCell,hx.inside,← mul_assoc,← mul_pow]
  norm_num

theorem Extracts.limit {c : GExact} {us vs : List Mode} {d e : ℂ}
    {w : Lattice} {v : ℂ} (h : Extracts c (pairSum us vs))
    (hu : ∀ᶠ z in 𝓝 0, Fit d us z) (hv : ∀ᶠ z in 𝓝 0, Fit e vs z) (he : d*e = 1)
    (hi : Limit (fun y => synth e vs (offset y)) w)
    (ho : Limit (fun x => dot (synth d us (offset x)) w) v) : c.val = v := by
  obtain ⟨p,h,rfl⟩ := h
  refine h.value (G := fun x => dot (synth d us (offset x)) w) ?_ ho
  filter_upwards [offset_limit.eventually hu] with x hx
  have hk := hi.map (dot (synth d us (offset x)))
  refine Limit.congr (g := fun y => pairSum us vs (offset x) (offset y)) hk ?_
  filter_upwards [offset_limit.eventually hv] with y hy
  exact dot_synth hx hy he

end YoungRuns1a.GJet
