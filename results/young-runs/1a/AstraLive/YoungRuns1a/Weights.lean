import AstraLive.YoungRuns1a.Bilateral

namespace YoungRuns1a
noncomputable section

def radius (x : Point) : ℝ := 1 + ‖x.1‖ + ‖x.2‖

theorem radius_pos (x : Point) : 0 < radius x := by unfold radius; positivity

theorem radius_triangle (x y : Point) : radius (x+y) ≤ radius x + radius y := by
  unfold radius
  rw [Prod.fst_add, Prod.snd_add]
  linarith [norm_add_le x.1 y.1, norm_add_le x.2 y.2]

def cap (R : ℕ) (x : Point) : ℝ := min (radius x) R

theorem cap_nonneg (R : ℕ) (x : Point) : 0 ≤ cap R x :=
  le_min (radius_pos _).le (Nat.cast_nonneg _)

theorem cap_lipschitz (R : ℕ) (x y : Point) : |cap R x - cap R y| ≤ radius (x-y) := by
  have hu : radius x ≤ radius (x-y) + radius y :=
    by simpa only [sub_add_cancel] using radius_triangle (x-y) y
  have hv : radius y ≤ radius (x-y) + radius x := by
    have he := radius_triangle (y-x) x
    rw [sub_add_cancel, show y-x = -(x-y) by abel,
      show radius (-(x-y)) = radius (x-y) by
        simp only [radius, Prod.fst_neg, Prod.snd_neg, norm_neg]] at he
    exact he
  unfold cap
  rw [abs_le]
  have hp := radius_pos (x-y)
  cases le_total (radius x) R with
  | inl h =>
    rw [min_eq_left h]
    rcases le_total (radius y) R with hy | hy
    · rw [min_eq_left hy]; constructor <;> linarith
    · rw [min_eq_right hy]; constructor <;> linarith
  | inr h =>
    rw [min_eq_right h]
    rcases le_total (radius y) R with hy | hy
    · rw [min_eq_left hy]; constructor <;> linarith
    · rw [min_eq_right hy]; constructor <;> linarith

theorem cap_point (R : ℕ) (u : Lattice) (x : Point) :
    ‖(cap R x : ℂ) * u.val x‖ ≤ ‖(((R : ℝ) : ℂ) • u : Lattice).val x‖ := by
  change _ ≤ ‖((R : ℝ) : ℂ) * u.val x‖
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (cap_nonneg _ _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

def weightLinear (R : ℕ) : Lattice →ₗ[ℂ] Lattice where
  toFun u := ⟨fun x => (cap R x : ℂ) * u.val x,
    ((((R : ℝ) : ℂ) • u : Lattice).property.norm).mono (cap_point R u)⟩
  map_add' u v := by
    apply lp.ext
    funext x
    exact mul_add _ _ _
  map_smul' c u := by
    apply lp.ext
    funext x
    exact mul_left_comm (cap R x : ℂ) c (u.val x)

def weight (R : ℕ) : Operator :=
  (weightLinear R).mkContinuous R fun u => by
    refine (lp.norm_mono (by norm_num) (y := (((R : ℝ) : ℂ) • u : Lattice))
      (cap_point R u)).trans_eq ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem weight_apply (R : ℕ) (u : Lattice) (x : Point) :
    (weight R u).val x = (cap R x : ℂ) * u.val x := rfl

theorem weight_pow (R m : ℕ) (u : Lattice) (x : Point) :
    ((weight R ^ m) u).val x = (cap R x : ℂ)^m * u.val x := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, weight_apply, ih, mul_assoc]

/-- Having every polynomial weight in ℓ², expressed by uniform bounds
on finite cutoffs of the weights. -/
def Rapid (u : Lattice) : Prop := ∀ m : ℕ, ∃ C : ℝ, ∀ R : ℕ, ‖(weight R ^ m) u‖ ≤ C

def rapidSpace : Submodule ℂ Lattice where
  carrier := {u | Rapid u}
  zero_mem' := by
    intro m
    exact ⟨0, by simp⟩
  add_mem' := by
    intro u v hu hv m
    obtain ⟨C,hC⟩ := hu m
    obtain ⟨D,hD⟩ := hv m
    refine ⟨C+D, fun R => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC R) (hD R))
  smul_mem' := by
    intro c u hu m
    obtain ⟨C,hC⟩ := hu m
    refine ⟨‖c‖*C, fun R => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC R) (norm_nonneg _)

end
end YoungRuns1a
