import AstraLive.HTailLimit

/-! The bilinear pairing of the limiting tail with itself is its
squared norm. Reality follows coordinatewise from the real jet field. -/
noncomputable section
namespace YoungRuns.HJet
open Filter Topology
open scoped ComplexConjugate

theorem Germ.natPow {p : HJet} {f : ℂ → ℂ} (h : Germ p f) (n : ℕ) :
    ∃ q, Germ q (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (show ∃ q, Germ q (fun _ => 1) from ⟨_,Germ.one⟩)
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    exact ⟨q*p,by simp only [pow_succ]; exact hq.mul h⟩

theorem seq_real {a : ℝ} {ps : List Term} {us : List Mode}
    (h : List.Forall₂ (Describes a) ps us) (i j : ℕ) :
    ∃ q, Germ q (fun z => seq us z i j) := by
  induction h with
  | nil => exact ⟨_,Germ.zero⟩
  | cons h _ ih =>
    obtain ⟨p,hp⟩ := h.x.natPow i
    obtain ⟨q,hq⟩ := h.y.natPow j
    obtain ⟨r,hr⟩ := ih
    exact ⟨_,(h.c.mul (hp.mul hq)).add hr⟩

theorem tail_real {b : Lattice} (h : Limit (tailColumn 1) b) : bar b = b := by
  apply lp.ext
  funext p
  change conj (b.val p) = b.val p
  by_cases hp : Quadrant p
  · obtain ⟨⟨i,j⟩,rfl⟩ := cell_of_inside hp
    obtain ⟨q,hq⟩ := seq_real describes_tail i j
    have he : Limit (fun x => seq tailModes (unitOffset x) i j) (b.val (cell (i,j))) := by
      refine (h.entry _).congr ?_
      filter_upwards [tail_lift (d := 1) (by norm_num)] with x hx
      change (tailColumn 1 x).val (i,j) = _
      rw [hx.inside,one_pow,one_mul]
    have hc : q.d.val = b.val (cell (i,j)) := Cubic.Tracks.angle hq he
    rw [← hc,HExact.val,Complex.conj_ofReal]
  · have hz : b.val p = 0 := by
      apply (h.entry p).unique
      refine Limit.congr (f := fun _ => 0) (by simp [Limit]) ?_
      filter_upwards [tail_lift (d := 1) (by norm_num)] with x hx
      exact (hx.outside p hp).symm
    simp [hz]

theorem tail_sq {b : Lattice} (h : Limit (tailColumn 1) b) :
    (total tailTerms tailTerms).val = ((‖b‖^2:ℝ) : ℂ) := by
  have hf := fit_near (d := 1) describes_tail (by norm_num)
  have he : Limit (fun x => dot (synth 1 tailModes (unitOffset x)) b) (dot b b) :=
    (h.map (dot b)).congr (Eventually.of_forall fun _ => dot_sym _ _)
  rw [norm_extract.limit hf hf (one_mul _) h he, dot, tail_real h,
    innerSL_apply_apply,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem pairing_interpret : pairValue.val = (cornerPairingH : ℂ) := by
  have he : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  unfold HExact.val
  apply congrArg Complex.ofReal
  unfold HExact.real QTwo.real pairValue cornerPairingH
  push_cast
  rw [he]
  ring

theorem norm_interpret : normValue.val = (cornerTailSqH : ℂ) := by
  have he : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  unfold HExact.val
  apply congrArg Complex.ofReal
  unfold HExact.real QTwo.real normValue cornerTailSqH
  push_cast
  rw [he]
  ring

end YoungRuns.HJet
