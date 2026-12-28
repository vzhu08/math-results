import AstraLive.GrowthWeight

namespace NonnegativeControl
open Set

noncomputable def tailWeight (d a b t : ℝ) : ℝ :=
  Real.exp (-d*(t-a)) + Real.exp (-d*(b-t))

structure Focus (L : Finset ℂ) (P : ℂ → Polynomial ℂ) (W R η d a b : ℝ) (u : ℂ) : Prop where
  mem : u ∈ L
  lo : 0 ≤ u.im
  hi : u.im ≤ W
  away : ∀ z ∈ L, ∀ x ∈ Icc a b, ∀ v ∈ (P z).roots, R ≤ |x-v.re|
  active : ∀ t ∈ Icc a b, 0 < weightAt P u t
  small : ∀ z ∈ L, u.im < z.im → ∀ t ∈ Icc a b,
    weightAt P z t ≤ η * (W-u.im + tailWeight d a b t) * weightAt P u t

lemma tail_pos (d a b t : ℝ) : 0 < tailWeight d a b t := by
  unfold tailWeight
  positivity

lemma wt_nn (P : ℂ → Polynomial ℂ) (z : ℂ) (t : ℝ) : 0 ≤ weightAt P z t := by
  unfold weightAt
  positivity

lemma tail_bound {d a b t : ℝ} (hd : 0 < d) (ht : t ∈ Icc a b) :
    tailWeight d a b t ≤ 2 := by
  have h (u : ℝ) (hu : 0 ≤ u) : Real.exp (-d*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu)
  unfold tailWeight
  linarith [h (t-a) (sub_nonneg.mpr ht.1),h (b-t) (sub_nonneg.mpr ht.2)]

end NonnegativeControl
