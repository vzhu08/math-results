import AstraLive.HModeValues

/-! The exponential weight and its reciprocal cancel before the outer
limit. The inner limit is in the norm of the weighted lattice space. -/
noncomputable section
namespace YoungRuns.HJet
open Filter Topology

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def Limit (f : ℝ → E) (v : E) :=
  Tendsto (fun x : ℝ => (x^3)⁻¹ • f x) (𝓝[≠] 0) (𝓝 ((-Complex.I) • v))

variable {f g : ℝ → E} {v w : E}

theorem Limit.map (h : Limit f v) (L : E →L[ℂ] F) :
    Limit (fun x => L (f x)) (L v) := by
  have hh := (L.continuous.tendsto _).comp h
  rw [map_smul] at hh
  exact hh.congr' (Eventually.of_forall fun x => L.map_smul_of_tower _ _)

theorem Limit.congr (h : Limit f v) (e : f =ᶠ[𝓝[≠] 0] g) : Limit g v :=
  Tendsto.congr' (e.mono fun x h => congrArg (fun u => (x^3)⁻¹ • u) h) h

theorem Limit.unique (h : Limit f v) (k : Limit f w) : v = w :=
  smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) (tendsto_nhds_unique h k)

end

def atCell (p : LatticePoint) := lp.evalCLM ℂ (fun _ : LatticePoint => ℂ) 2 p

theorem Limit.entry {f : ℝ → Lattice} {v : Lattice} (h : Limit f v) (p : LatticePoint) :
    Limit (fun x => (f x).val p) (v.val p) := h.map (atCell p)

def rightColumn (d : ℂ) (x : ℝ) := synth d rightModes (unitOffset x)
def leftColumn (x : ℝ) := synth (5/6) leftModes (unitOffset x)

theorem right_lift {d : ℂ} (hd : ‖d‖ ≤ 6/5) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), LiftQ d (rightColumn d x) (chartError (0,x,0)) := by
  have hs : ‖d‖ * (3/4) < 1 := by linarith
  filter_upwards [offset_limit.eventually (fit_near describes_right hs)] with x hx
  rw [← seq_right]
  exact synth_lift hx

theorem right_limit {d : ℂ} (hd : ‖d‖ ≤ 6/5) :
    ∃ v, Limit (rightColumn d) v := by
  obtain ⟨F,h,hf⟩ := residual_wall_extension hd
  refine ⟨waveJet F, Limit.congr (f := fun x => F (0,x,0)) (waveJet_limit h) ?_⟩
  filter_upwards [angle_line.eventually hf,right_lift hd] with x hx hy
  exact hx.unique hy

theorem compare_lifts {d : ℂ} {v w : Lattice} (hd : ‖d‖ ≤ 6/5)
    (h : Limit (rightColumn 1) v) (k : Limit (rightColumn d) w) :
    LiftQ d w (restrictQ v) := by
  constructor
  · intro p hp
    apply (k.entry p).unique
    refine Limit.congr (f := fun _ => 0) ?_ ?_
    · simp [Limit]
    filter_upwards [right_lift hd] with x hx
    exact (hx.outside p hp).symm
  · intro i j
    have he := (h.entry (i,j)).map ((d^(i+j)) • ContinuousLinearMap.id ℂ ℂ)
    refine (k.entry (i,j)).unique (he.congr ?_)
    filter_upwards [right_lift hd,right_lift (d := 1) (by norm_num)] with x hx hy
    change d^(i+j) * (rightColumn 1 x).val (i,j) = _
    rw [hx.inside,hy.inside,one_pow,one_mul]

def testWave (v : Lattice) (p : AngularPoint) :=
  ∑' q : ℕ × ℕ, v.val (cell q.swap) * chartWave p q.1 q.2

theorem dot_left {v w : Lattice} (h : LiftQ (6/5) w (restrictQ v)) :
    ∀ᶠ x in 𝓝[≠] (0:ℝ), dot (leftColumn x) w = testWave v (0,x,0) := by
  have hs : ‖(5/6:ℂ)‖ * 1 < 1 := by norm_num
  filter_upwards [offset_limit.eventually (fit_near describes_left hs)] with x hx
  have hl := synth_lift hx
  rw [dot_sym,← (dot_cells w (leftColumn x) h.outside).tsum_eq,testWave,
    ← (Equiv.prodComm ℕ ℕ).tsum_eq (fun q : ℕ × ℕ => v.val (cell q.swap) * chartWave (0,x,0) q.1 q.2)]
  apply tsum_congr
  rintro ⟨i,j⟩
  change w.val (i,j) * (synth _ _ _).val (i,j) = v.val (i,j) * chartWave (0,x,0) j i
  rw [h.inside,hl.inside,seq_left,mul_mul_mul_comm,← mul_pow,show (6/5:ℂ)*(5/6) = 1 by norm_num,
    one_pow,one_mul]
  rfl

theorem Extracts.limit {c : HExact} {us vs : List Mode} {d e : ℂ}
    {w : Lattice} {v : ℂ} (h : Extracts c (pairSum us vs))
    (hu : ∀ᶠ z in 𝓝 0, Fit d us z) (hv : ∀ᶠ z in 𝓝 0, Fit e vs z) (he : d*e = 1)
    (hi : Limit (fun y => synth e vs (unitOffset y)) w)
    (ho : Limit (fun x => dot (synth d us (unitOffset x)) w) v) : c.val = v := by
  obtain ⟨p,h,rfl⟩ := h
  refine h.value (G := fun x => dot (synth d us (unitOffset x)) w) ?_ ho
  filter_upwards [offset_limit.eventually hu] with x hx
  have hk := hi.map (dot (synth d us (unitOffset x)))
  refine Limit.congr (g := fun y => pairSum us vs (unitOffset x) (unitOffset y)) hk ?_
  filter_upwards [offset_limit.eventually hv] with y hy
  exact dot_synth hx hy he

theorem pairing_jet {v : Lattice} {F : AngularPoint → ℂ}
    (h : Limit (rightColumn 1) v) (hf : WallZeros F)
    (he : ∀ᶠ p in 𝓝 0, F p = testWave v p) :
    waveJet F = (total leftTerms rightTerms).val := by
  obtain ⟨w,hw⟩ := right_limit (d := 6/5) (by norm_num)
  have hl := dot_left (compare_lifts (by norm_num) h hw)
  refine (pairing_extract.limit
    (fit_near (d := 5/6) describes_left (by norm_num))
    (fit_near (d := 6/5) describes_right (by norm_num)) (by norm_num) hw ?_).symm
  refine Limit.congr (f := fun x => F (0,x,0)) (waveJet_limit hf) ?_
  filter_upwards [angle_line.eventually he,hl] with x hx hy
  exact hx.trans hy.symm

end YoungRuns.HJet
