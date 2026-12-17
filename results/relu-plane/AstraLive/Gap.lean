import AstraLive.Rounding
import AstraLive.Fibers

noncomputable section
namespace Plane
variable {m k c : ℕ}

theorem gap (f : CNF m k c) (h : ¬ trueQ f) :
    ∃ Y : ℝ, 1 < Y ∧ Y < 2 ∧ ∀ t : ℝ, 0 < t → t < (1/2 : ℝ)^m / 4 →
      (Y,t) ∉ Set.range (planeMap f) := by
  unfold trueQ at h
  obtain ⟨u,hu⟩ := not_forall.mp h
  let e := (1/2 : ℝ)^m / 8
  have hep : 0 < e := by unfold e; positivity
  have he : e ≤ 1/8 := by
    unfold e
    linarith [pow_le_one₀ (n := m) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  have hr : radius m = 4*e := by unfold radius e; ring
  let Y := 1 + pack m u (1/2)
  have hy : 1+4*e ≤ Y ∧ Y ≤ 2-4*e := by
    unfold Y
    constructor <;> linarith [margin u]
  refine ⟨Y,by linarith,by linarith,?_⟩
  rintro t ht ht' ⟨⟨p,q,x,y⟩,eq⟩
  have heq : |p|-|q| = Y := congrArg Prod.fst eq
  have hval : 2*height (count m k c) (cost f x y) (y 0) (|p|-|q|) p = t :=
    congrArg Prod.snd eq
  rw [heq] at hval
  have hsmall : height (count m k c) (cost f x y) (y 0) Y p < e := by
    unfold e
    linarith
  have hp : Y ≤ |p| := by linarith [abs_nonneg q]
  rcases le_total p 0 with hneg|hpos
  · rw [abs_of_nonpos hneg] at hp
    have hbad := negative_bound (M := count m k c) (v := y 0)
      (cost_bounds f x y).2 (show 1 ≤ Y by linarith) (show p ≤ -Y by linarith)
    linarith
  rw [abs_of_nonneg hpos] at hp
  obtain ⟨hw,hp',hcap⟩ := positive_bound (cost_bounds f x y).1
    (by linarith : 1 ≤ Y) (by linarith) hp hsmall
  obtain ⟨b,hb,hclose⟩ := round_cost hw he
  have hlast := abs_lt.mp (cap_small hcap (by linarith))
  have hnear : |pack m u (1/2) -
      pack m (fun i => b (.inl i)) (ramp (y (Fin.last m)))| < radius m := by
    have hY : Y = 1 + pack m u (1/2) := rfl
    rw [abs_lt]
    constructor <;> linarith only [hlast,hp',hp,hr,hY,abs_lt.mp hclose]
  have hs := separate u (fun i => b (.inl i)) ⟨ramp_nn _,ramp_le _⟩ hnear
  exact hu ⟨b,fun i => congrFun hs.symm i,hb⟩

end Plane
