import AstraLive.YoungRuns1a.TestFunction

namespace YoungRuns1a
open MeasureTheory
open scoped ComplexConjugate Classical
noncomputable section

def delta (x : Point) : Lattice := lp.single 2 x 1

theorem delta_rapid (x : Point) : Rapid (delta x) := by
  refine finite_rapid ⟨{x},fun y hy => ?_⟩
  simp only [Finset.mem_singleton] at hy
  simp [delta,lp.single_apply,hy]

theorem signal_delta (q : Cell) (θ : Angle) :
    signal (delta (liftCell q)) θ = conj (alternant q θ) := by
  rw [signal, tsum_eq_single q]
  · simp [signalTerm, delta, lp.single_apply]
  · intro p hp
    simp [signalTerm, delta, lp.single_apply, show liftCell p ≠ liftCell q from
      fun h => hp (lift_injective h)]

theorem signal_off {y : Point} (hy : ¬ Quadrant y) (θ : Angle) :
    signal (delta y) θ = 0 := by
  rw [signal]
  refine (tsum_eq_sum (s := ∅) ?_).trans (Finset.sum_empty)
  intro p _
  have he : liftCell p ≠ y := by
    intro h
    apply hy
    rw [← h]
    simp [Quadrant,liftCell]
  simp [signalTerm, delta, lp.single_apply, he]

variable {φ : Columns} {F : Operator}

theorem Represents.entry (h : Represents φ F) (p q : Cell) :
    YoungRuns1a.entry F (liftCell p) (liftCell q) =
      ∫ θ, φ p θ * conj (alternant q θ) ∂torus := by
  change (F (delta (liftCell q))).val (liftCell p) = _
  simp only [h.apply (delta_rapid _),signal_delta]

theorem Represents.entry_off (h : Represents φ F) {x y : Point}
    (he : ¬ (Quadrant x ∧ Quadrant y)) :
    YoungRuns1a.entry F x y = 0 := by
  change (F (delta y)).val x = 0
  by_cases hx : Quadrant x
  · have hy : ¬ Quadrant y := fun h => he ⟨hx,h⟩
    rw [h _ (delta_rapid _), fill, ite_eq_left hx]
    simp [coeffIntegral,signal_off hy]
  · exact h.off (delta_rapid _) hx

def frequencyDiff (p q : Cell) (i : Band) (r : Order3) :=
  bandFreq i.1 p - bandFreq r q

def mixedTerm (a : Profile) (p q : Cell) (i : Band) (r : Order3) :=
  conj (sign3 r) * modal (a i (depth i.2 p)) (frequencyDiff p q i r)

theorem mixed_entries {a : Profile} (h : Represents (bands a) F)
    (ha : ∀ i n, Continuous (a i n)) (p q : Cell) :
    entry F (liftCell p) (liftCell q) =
      ∑ i : Band, ∑ r : Order3, mixedTerm a p q i r := by
  rw [h.entry]
  let f (i : Band) (r : Order3) (θ : Angle) :=
    conj (sign3 r) * (a i (depth i.2 p) θ * mode (frequencyDiff p q i r) θ)
  have hi (i r) : Integrable (f i r) torus :=
    integrable_torus (continuous_const.mul ((ha _ _).mul (mode_continuous _)))
  have he (θ : Angle) :
      bands a p θ * conj (alternant q θ) = ∑ i, ∑ r, f i r θ := by
    rw [bands,alternant,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp only [slice,f,frequencyDiff,mode_sub,map_mul,bandFreq]
    ring
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun r _ => hi i r)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun r _ => hi i r)]
  simp only [f, integral_const_mul, mixedTerm, modal]

theorem frequency_bound (p q : Cell) (i : Band) (r : Order3) :
    radius (liftCell q - liftCell p) ≤ 11 * radius (frequencyDiff p q i r) := by
  have hh := gap_bound (bandFreq i.1 p) (bandFreq r q)
  simp only [bandFreq, strictFreq] at hh
  rw [gaps_freq (by omega) (by omega), gaps_freq (by omega) (by omega)] at hh
  have he : (((p.1:ℤ)+1,(p.2:ℤ)+1) : Point) - ((q.1:ℤ)+1,(q.2:ℤ)+1) =
      -(liftCell q - liftCell p) := by ext <;> simp [liftCell]
  rw [he, show radius (-(liftCell q - liftCell p)) = radius (liftCell q - liftCell p) by
    simp only [radius,Prod.fst_neg,Prod.snd_neg,norm_neg]] at hh
  exact hh

end
end YoungRuns1a
