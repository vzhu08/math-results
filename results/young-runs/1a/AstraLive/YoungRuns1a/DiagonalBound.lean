import AstraLive.YoungRuns1a.Weights

namespace YoungRuns1a
noncomputable section

def entry (A : Operator) (x y : Point) : ℂ := (A (lp.single 2 y (1:ℂ))).val x

/-- An absolutely summable bound on the diagonals, with polynomial
moments of every order. The summation variable is a displacement. -/
def Localized (A : Operator) : Prop := ∀ n : ℕ, ∃ F : Point → ℝ, Summable F ∧
  ∀ x d : Point, radius d ^ n * ‖entry A x (x+d)‖ ≤ F d

theorem entry_sum (A : Operator) (u : Lattice) (x : Point) :
    HasSum (fun d => entry A x (x+d) * u.val (x+d)) ((A u).val x) := by
  let φ := (lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x).comp A
  have hs := (Equiv.addLeft x).hasSum_iff.mpr
    (φ.hasSum (lp.hasSum_single (by norm_num) u))
  apply hs.congr_fun
  intro d
  change entry A x (x+d) * u.val (x+d) = φ (lp.single 2 (x+d) (u.val (x+d)))
  rw [show lp.single 2 (x+d) (u.val (x+d)) = (u.val (x+d)) •
    (lp.single 2 (x+d) (1:ℂ) : Lattice) by rw [← lp.single_smul, smul_eq_mul, mul_one],
    map_smul, smul_eq_mul, mul_comm]
  rfl

/-- Sum along diagonals in ℓ². This also works for a family of matrices
with the same summable majorant. -/
theorem diagonal_bound {g : Point → Point → ℂ} {F : Point → ℝ} {u v : Lattice}
    (hf : Summable F) (h₀ : ∀ d, 0 ≤ F d)
    (hg : ∀ x d, ‖g d x‖ ≤ F d * ‖u.val (x+d)‖)
    (hs : ∀ x, HasSum (fun d => g d x) (v.val x)) :
    ‖v‖ ≤ (∑' d, F d) * ‖u‖ := by
  let M (d : Point) := (F d : ℂ) • shift d u
  have hM (d x : Point) : ‖g d x‖ ≤ ‖(M d).val x‖ := by
    change _ ≤ ‖(F d : ℂ) * u.val (x+d)‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h₀ _)]
    exact hg x d
  let w (d : Point) : Lattice := ⟨g d, (M d).property.norm.mono (hM d)⟩
  have hw (d : Point) : ‖w d‖ ≤ F d * ‖u‖ := by
    refine (lp.norm_mono (by norm_num) (y := M d) (hM d)).trans_eq ?_
    unfold M
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h₀ _),
      shift_norm]
  have hsum := (hf.mul_right ‖u‖).of_norm_bounded hw
  have he : (∑' d, w d) = v := by
    apply lp.ext
    funext x
    exact ((lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x).hasSum hsum.hasSum).unique (hs x)
  exact (hsum.hasSum_iff.mpr he).norm_le_of_bounded (hf.hasSum.mul_right ‖u‖) hw

theorem radius_one (x : Point) : 1 ≤ radius x := by
  unfold radius
  linarith [norm_nonneg x.1, norm_nonneg x.2]

theorem weight_difference {a b r : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hd : |a-b| ≤ r) (m : ℕ) :
    |a^(m+1)-b^(m+1)| ≤ (2*r)^(m+1)*b^m := by
  have hb' : 0 ≤ b := by linarith
  have hr' : 0 ≤ r := by linarith
  have hle : a ≤ 2*r*b := by
    nlinarith [(abs_le.mp hd).2, mul_le_mul_of_nonneg_right hr hb',
      mul_le_mul_of_nonneg_left hb hr']
  induction m with
  | zero => simpa using hd.trans (show r ≤ 2*r by linarith)
  | succ m ih =>
    rw [show a^(m+1+1)-b^(m+1+1) = a^(m+1)*(a-b)+(a^(m+1)-b^(m+1))*b by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha _), abs_of_nonneg hb']
    refine (add_le_add (mul_le_mul (pow_le_pow_left₀ ha hle (m+1)) hd
      (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right ih hb')).trans ?_
    rw [mul_pow (2*r)]
    rw [mul_assoc _ (b^m) b, ← pow_succ b m, pow_succ (2*r) (m+1)]
    have h : 0 ≤ (2*r)^(m+1)*b^(m+1) := by positivity
    linarith only [mul_le_mul_of_nonneg_right hr h]

end
end YoungRuns1a
