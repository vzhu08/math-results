import AstraLive.YoungRuns1a.Slices
import AstraLive.YoungRuns1a.ColumnForms
import AstraLive.YoungRuns1a.Coercivity

namespace YoungRuns1a
open MeasureTheory
open scoped Classical
noncomputable section

theorem column_sum {ι : Type*} [Fintype ι] {f : ι → Columns} {a : ℝ}
    (hf : ∀ i p, Continuous (f i p)) (h : ∀ i, ColumnBound (f i) a) :
    ColumnBound (fun p θ => ∑ i, f i p θ) ((Fintype.card ι : ℝ)^2 * a) := by
  intro s v
  let g (i : ι) (θ : Angle) := ∑ p ∈ s, v p * f i p θ
  have hg (i : ι) : Integrable (fun θ => ‖g i θ‖^2) torus := integrable_torus
    ((continuous_finsetSum _ (fun p _ => continuous_const.mul (hf i p))).norm.pow 2)
  have he (θ : Angle) : ∑ p ∈ s, v p * ∑ i, f i p θ = ∑ i, g i θ := by
    simp only [g, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [he]
  calc
    _ ≤ ∫ θ, (Fintype.card ι : ℝ) * ∑ i, ‖g i θ‖^2 ∂torus := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_finsetSum _ (fun i _ => hg i)).const_mul _) ?_
      apply Filter.Eventually.of_forall
      intro θ
      simpa using norm_sum_mul_sq Finset.univ (fun _ => (1:ℂ)) (fun i => g i θ)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hg i)]
      have hh : (∑ i, ∫ θ, ‖g i θ‖^2 ∂torus) ≤ ∑ _i : ι, a * ∑ p ∈ s, ‖v p‖^2 :=
        Finset.sum_le_sum fun i _ => h i s v
      refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

abbrev Band := Order3 × Fin 3

def depth (i : Fin 3) (p : Cell) : ℕ := if i = 0 then 0 else if i = 1 then p.1 else p.2

def bandFreq (r : Order3) (p : Cell) := strictFreq p r

theorem band_injective (r : Order3) : Function.Injective (bandFreq r) := by
  intro p q h
  exact congrArg Prod.fst (strict_injective (a₁ := (p,r)) (a₂ := (q,r)) h)

abbrev Profile := Band → ℕ → Angle → ℂ

def bands (a : Profile) : Columns :=
  fun p θ => ∑ i : Band, slice (bandFreq i.1) (depth i.2) (a i) p θ

theorem bands_continuous {a : Profile} (ha : ∀ i n, Continuous (a i n))
    (p : Cell) : Continuous (bands a p) :=
  continuous_finsetSum _ fun i _ => (ha i _).mul (mode_continuous _)

theorem bands_bound {a : Profile} {ε : ℝ} (ha : ∀ i n, Continuous (a i n))
    (hb : ∀ i n θ, ‖a i n θ‖ ≤ ε * (3/4)^n) :
    ColumnBound (bands a) (18^2*(4*ε^2)) := by
  have he : (Fintype.card Band : ℝ) = 18 := by norm_num [Band, card_order3]
  rw [← he]
  exact column_sum (f := fun i : Band => slice (bandFreq i.1) (depth i.2) (a i))
    (fun i _ => (ha _ _).mul (mode_continuous _))
    (fun i => slice_bound (band_injective _) _ (hb i))

theorem bands_small {a : Profile} (ha : ∀ i n, Continuous (a i n))
    (hb : ∀ i n θ, ‖a i n θ‖ ≤ (1/128) * (3/4)^n) :
    ColumnBound (bands a) (1/6) := by
  intro s v
  exact (bands_bound ha hb s v).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end
end YoungRuns1a
