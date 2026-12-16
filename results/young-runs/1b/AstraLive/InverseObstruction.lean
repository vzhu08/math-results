import AstraLive.TriangularInversion
import AstraLive.CriticalSeries

/-! Recover the original formal obstruction from analytic parametrix data.
Linearity and symmetry of the coefficients follow from uniqueness. -/

noncomputable section
namespace YoungRuns

open Filter Polynomial LogObstruction
open scoped Topology

variable {f g : ℝ → ℂ} {P Q : ℕ → Polynomial ℂ}

theorem HasLogExpansion.congr (h : HasLogExpansion f P) (e : f =ᶠ[𝓝[>] (0 : ℝ)] g) :
    HasLogExpansion g P := by
  intro n
  apply (h n).congr'
  filter_upwards [e] with x hx
  rw [hx]

theorem HasLogExpansion.add (h : HasLogExpansion f P) (k : HasLogExpansion g Q) :
    HasLogExpansion (fun s => f s + g s) (fun n => P n + Q n) := by
  intro n
  have hl := (h n).add (k n)
  rw [add_zero] at hl
  apply hl.congr
  intro x
  simp only [eval_add, mul_add, Finset.sum_add_distrib]
  ring

theorem HasLogExpansion.scale (h : HasLogExpansion f P) (c : ℂ) :
    HasLogExpansion (fun s => c * f s) (fun n => C c * P n) := by
  intro n
  have hl := (tendsto_const_nhds (x := c)).mul (h n)
  rw [mul_zero] at hl
  apply hl.congr
  intro x
  simp only [eval_mul, eval_C, ← mul_div_assoc, mul_sub, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

namespace Correction

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Correction V}
variable {R : ℝ → V → V →ₗ[ℂ] ℂ}

def Estimates.coeffMap (h : D.Estimates R) (n j : ℕ) (x : V) : V →ₗ[ℂ] ℂ where
  toFun y := (D.poly n x y).coeff j
  map_add' y z := by
    have hh := ((h.expansion x y).add (h.expansion x z)).congr
      (g := fun s => R s x (y+z)) (Eventually.of_forall fun s => (map_add _ _ _).symm)
    have he := congrFun (log_expansion_unique (h.expansion x (y+z)) hh) n
    rw [he, coeff_add]
  map_smul' c y := by
    have hh := ((h.expansion x y).scale c).congr
      (g := fun s => R s x (c • y)) (Eventually.of_forall fun s => by simp)
    have he := congrFun (log_expansion_unique (h.expansion x (c • y)) hh) n
    rw [he, coeff_C_mul]
    rfl

omit [AddCommGroup V] [Module ℂ V] in
theorem coeff_identity (D : Correction V) (n j : ℕ) (x y : V) :
    (D.poly n x y).coeff j +
      (∑ i ∈ Finset.range n, (D.poly (n-(i+1)) x (D.A (i+1) y)).coeff j) +
      (if j = 0 then 0 else
        ∑ i ∈ Finset.range n, (D.poly (n-(i+1)) x (D.B (i+1) y)).coeff (j-1)) =
      (D.K n x y).coeff j := by
  have he := congrArg (fun p : Polynomial ℂ => p.coeff j) (D.poly_rec n x y)
  cases j <;> simpa only [coeff_add, finsetSum_coeff, layer, coeff_X_mul_zero, coeff_X_mul,
    Finset.sum_add_distrib, Finset.sum_const_zero, add_zero, add_assoc, Nat.succ_ne_zero,
    Nat.add_sub_cancel, ↓reduceIte] using he

/-- Only the sparse leading data for T and K, and two nonvanishing tests. -/
structure LeadingData (D : Correction V) where
  d : ℕ
  hd : 0 < d
  o : V
  e : V
  h : V → ℂ
  v : V → ℂ
  k_many : ∀ n j x y, 2 ≤ j → (D.K n x y).coeff j = 0
  k_low : ∀ n x y, n < d → (D.K n x y).coeff 1 = 0
  b_low : ∀ i y, i < d → D.B i y = 0
  k_first : ∀ x y, (D.K d x y).coeff 1 = h x * v y
  b_first : ∀ y, D.B d y = v y • e
  detected : ∃ y, v y ≠ 0
  at_origin : h o - (D.K 0 o e).coeff 0 ≠ 0
  coupling : h e - (D.K 0 e e).coeff 0 ≠ 0

def SymmetricGerm (R : ℝ → V → V →ₗ[ℂ] ℂ) :=
  ∀ x y, (fun s => R s x y) =ᶠ[𝓝[>] (0 : ℝ)] (fun s => R s y x)

def Estimates.obstruction (h : D.Estimates R) (hs : SymmetricGerm R)
    (L : D.LeadingData) : Expansion ℂ V where
  d := L.d
  hd := L.hd
  o := L.o
  e := L.e
  h := L.h
  v := L.v
  A := D.A
  B := D.B
  K n j x y := (D.K n x y).coeff j
  R := h.coeffMap
  identity := D.coeff_identity
  k_many := L.k_many
  k_low := L.k_low
  b_low := L.b_low
  k_first := L.k_first
  b_first := L.b_first
  symm x y := by
    have he := congrFun (log_expansion_unique ((h.expansion x y).congr (hs x y))
      (h.expansion y x)) L.d
    exact congrArg (fun p : Polynomial ℂ => p.coeff 1) he
  detected := L.detected
  at_origin := by
    change L.h L.o - (D.poly 0 L.o L.e).coeff 0 ≠ 0
    rw [poly_zero]
    exact L.at_origin
  coupling := by
    change L.h L.e - (D.poly 0 L.e L.e).coeff 0 ≠ 0
    rw [poly_zero]
    exact L.coupling

theorem no_recurrence_of_product {a : ℕ → ℂ} {d : ℕ} {c : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hm : DiskMoments (stretch d a) c)
    (h : D.Estimates R) (hs : SymmetricGerm R) (L : D.LeadingData)
    (he : criticalSeries d c a =ᶠ[𝓝[>] (0 : ℝ)] fun s => R s L.o L.o) :
    ¬ EventuallyPRecursive a :=
  no_recurrence_of_expansion hd hc hm (h.obstruction hs L)
    (Q := fun n => D.poly n L.o L.o) rfl ((h.expansion L.o L.o).congr he.symm)

end Correction
end YoungRuns
