import AstraLive.YoungRuns1a.RegularPart
import AstraLive.YoungRuns1a.KernelDecay

namespace YoungRuns1a
open Filter
open scoped Topology Classical ContDiff
noncomputable section

def heavy (m : ℕ) (u : Lattice) : Lattice :=
  ∑' x : Point, lp.single 2 x ((radius x : ℂ)^m * u.val x)

theorem heavy_coord {u : Lattice} (h : Rapid u) (m : ℕ) (x : Point) :
    (heavy m u).val x = (radius x : ℂ)^m * u.val x := by
  have hh : Summable (fun z : Point =>
      (lp.single 2 z ((radius z : ℂ)^m * u.val z) : Lattice)) := by
    apply (rapid_moments h m).of_norm_bounded
    intro z
    rw [lp.norm_single (by norm_num),norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg (radius_pos _).le]
  have he := ((lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x).hasSum hh.hasSum).tsum_eq
  rw [heavy,← show _ = (∑' z, lp.single 2 z ((radius z : ℂ)^m * u.val z) : Lattice).val x from he,
    tsum_eq_single x]
  · change (lp.single 2 x _ : Lattice).val x = _
    simp [lp.single_apply]
  · intro y hy
    change (lp.single 2 y _ : Lattice).val x = 0
    simp [lp.single_apply,Ne.symm hy]

theorem RegularPart.const {u : Lattice} (h : Rapid u) : RegularPart (fun _ => u) :=
  fun m => ⟨fun _ => heavy m u,contDiff_const,Eventually.of_forall fun _ => heavy_coord h _⟩

theorem RegularPart.sub {u v : ℝ → Lattice} (h : RegularPart u) (h' : RegularPart v) :
    RegularPart (fun s => u s - v s) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem radius_shift (d x : Point) : radius x ≤ 2*radius d * radius (x+d) := by
  have hh := radius_triangle (x+d) (-d)
  rw [add_neg_cancel_right, show radius (-d) = radius d by simp [radius]] at hh
  nlinarith [radius_one d,radius_one (x+d)]

theorem heavy_shift_bound {u : Lattice} (hu : Rapid u) (d : Point) (m : ℕ) :
    ∃ v : Lattice, (∀ x, v.val x = (radius x : ℂ)^m * (translate d u).val x) ∧
      ‖v‖ ≤ (2*radius d)^m * ‖heavy m u‖ := by
  let w := ((2*radius d : ℝ) : ℂ)^m • shift d (heavy m u)
  let f (x : Point) := (radius x : ℂ)^m * (translate d u).val x
  have he (x : Point) : ‖f x‖ ≤ ‖w.val x‖ := by
    unfold f w
    rw [translate_apply]
    split
    · rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,shift_apply,heavy_coord hu]
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (radius_pos _).le,
        Real.norm_of_nonneg (show 0 ≤ 2*radius d from mul_nonneg (by norm_num) (radius_pos _).le),
        ← mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (radius_pos _).le (radius_shift _ _) _) (norm_nonneg _)
    · rw [mul_zero,norm_zero]; exact norm_nonneg _
  let v : Lattice := ⟨f,w.property.norm.mono he⟩
  refine ⟨v,fun _ => rfl,(lp.norm_mono (by norm_num) (x := v) (y := w) he).trans_eq ?_⟩
  unfold w
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg
    (mul_nonneg (by norm_num) (radius_pos _).le),shift_norm]

end
end YoungRuns1a
