import AstraLive.Moments
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Dual

abbrev E := Bool → C(ℝ, ℝ)

/-- Coefficients with the zeroth mode excluded. -/
def coeffs : Submodule ℝ (ℕ → ℝ) where
  carrier := {q | (Function.support q).Finite ∧ q 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    exact ⟨(hf.1.union hg.1).subset (Function.support_add _ _),
      by simp [hf.2, hg.2]⟩
  smul_mem' := by
    intro r f hf
    refine ⟨hf.1.subset ?_, by simp [hf.2]⟩
    intro n hn
    rw [Function.mem_support] at hn ⊢
    exact fun he => hn (by simp [he])

lemma pair_summable (q : coeffs) (a : ℕ → ℝ) :
    Summable (fun n => q.val n * a n) :=
  summable_of_hasFiniteSupport (q.property.1.subset (Function.support_mul_subset_left _ _))

def objective (a : ℕ → ℝ) : coeffs →ₗ[ℝ] ℝ where
  toFun q := pair q.val a
  map_add' q r := by
    simp only [pair, Submodule.coe_add, Pi.add_apply, add_mul]
    exact (pair_summable q a).tsum_add (pair_summable r a)
  map_smul' t q := by
    simp only [pair, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, tsum_mul_left]

def wave (i : Bool) (s : ℝ) (n : ℕ) : ℝ := (if i then sign n else 1) * φ n s

lemma poly_obj (q : coeffs) (i : Bool) (s : ℝ) :
    poly q.val i s = objective (wave i s) q := by
  change _ = pair q.val (wave i s)
  unfold poly pair
  apply tsum_congr
  intro n
  unfold wave
  ring

lemma continuous_poly (q : coeffs) (i : Bool) : Continuous (poly q.val i) := by
  have he : poly q.val i =
      fun s => ∑ n ∈ q.property.1.toFinset, (if i then sign n else 1) * q.val n * φ n s := by
    ext s
    apply tsum_eq_sum
    intro n hn
    have : q.val n = 0 := by simpa [Function.mem_support] using hn
    simp [this]
  rw [he]
  unfold φ
  fun_prop

def synthesis : coeffs →ₗ[ℝ] E where
  toFun q i := ⟨poly q.val i, continuous_poly q i⟩
  map_add' q r := by
    ext i s
    change poly (q + r).val i s = poly q.val i s + poly r.val i s
    simp only [poly_obj, map_add]
  map_smul' t q := by
    ext i s
    change poly (t • q).val i s = t * poly q.val i s
    simp only [poly_obj, map_smul, smul_eq_mul]

def mode (n : ℕ) (hn : 0 < n) : coeffs := by
  refine ⟨fun j => if j = n then (1:ℝ) else 0, ?_, by simp [hn.ne]⟩
  exact (finite_singleton n).subset fun j hj => by
    simpa [Function.mem_support] using hj

lemma objective_mode (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    objective a (mode n hn) = a n := by
  change pair _ _ = _
  rw [pair, tsum_eq_single n]
  · simp [mode]
  · intro j hj; simp [mode,hj]

lemma synthesis_mode (n : ℕ) (hn : 0 < n) (i : Bool) (s : ℝ) :
    synthesis (mode n hn) i s = wave i s n := by
  change poly (mode n hn).val i s = _
  rw [poly_obj, objective_mode]

def cone (S : ℝ) : PointedCone ℝ E where
  carrier := {f | ∀ i : Bool, ∀ s ∈ Icc 0 S, 0 ≤ f i s}
  zero_mem' := by intro i s hs; exact le_rfl
  add_mem' := by
    intro f g hf hg i s hs
    exact add_nonneg (hf i s hs) (hg i s hs)
  smul_mem' := by
    intro t f hf i s hs
    exact mul_nonneg t.property (hf i s hs)

lemma cone_zero (S : ℝ) : (0 : E) ∈ cone S := (cone S).zero_mem

lemma enough_modes (S : ℝ) (y : E) : ∃ q : coeffs, synthesis q + y ∈ cone S := by
  obtain ⟨B₀,h₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) S) (y false).continuous.continuousOn
  obtain ⟨B₁,h₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) S) (y true).continuous.continuousOn
  let B := max 0 (max B₀ B₁)
  have hB : 0 ≤ B := le_max_left _ _
  have hy : ∀ i, ∀ s ∈ Icc (0:ℝ) S, -y i s ≤ B := by
    intro i s hs
    apply (neg_le_abs _).trans
    rw [← Real.norm_eq_abs]
    apply le_trans _ (le_max_right _ _)
    cases i
    · exact (h₀ s hs).trans (le_max_left _ _)
    · exact (h₁ s hs).trans (le_max_right _ _)
  have hp : 0 < φ 1 S := Real.exp_pos _
  refine ⟨(B / φ 1 S) • mode 1 Nat.one_pos, ?_⟩
  intro i s hs
  rw [map_smul]
  change 0 ≤ B / φ 1 S * synthesis (mode 1 Nat.one_pos) i s + y i s
  rw [synthesis_mode, wave, show sign 1 = 1 by norm_num [sign],
    show (if i then (1:ℝ) else 1) = 1 by cases i <;> rfl, one_mul]
  apply neg_le_iff_add_nonneg.mp
  apply (hy i s hs).trans
  have hmono : φ 1 S ≤ φ 1 s := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hs.2 (neg_nonpos.mpr (sq_nonneg _)))
  exact le_trans (div_mul_cancel₀ B hp.ne').ge
    (mul_le_mul_of_nonneg_left hmono (div_nonneg hB hp.le))

lemma factor_objective (a : ℕ → ℝ) (S : ℝ)
    (hpos : ∀ q : coeffs, synthesis q ∈ cone S → 0 ≤ objective a q) :
    ∃ f : LinearMap.range synthesis →ₗ[ℝ] ℝ,
      ∀ q : coeffs, f (synthesis.rangeRestrict q) = objective a q := by
  obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective
    synthesis.rangeRestrict synthesis.range_rangeRestrict
  refine ⟨(objective a).comp g, ?_⟩
  intro q
  let p := g (synthesis.rangeRestrict q)
  have he : synthesis p = synthesis q := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg (synthesis.rangeRestrict q))
  change objective a p = objective a q
  apply le_antisymm
  · rw [← sub_nonneg, ← map_sub]
    apply hpos
    rw [map_sub, he, sub_self]
    exact cone_zero S
  · rw [← sub_nonneg, ← map_sub]
    apply hpos
    rw [map_sub, he, sub_self]
    exact cone_zero S

def part (S : ℝ) (f : C(ℝ, ℝ)) := ∫ x in Icc 0 S, max (f x) 0

def cost (S C : ℝ) (f : E) := C * (part S (f false) + part S (f true))

lemma part_scale (S t : ℝ) (ht : 0 < t) (f : C(ℝ, ℝ)) :
    part S (t • f) = t * part S f := by
  unfold part
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change max (t * f x) 0 = _
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero]

lemma part_sub (S : ℝ) (f g : C(ℝ, ℝ)) : part S (f + g) ≤ part S f + part S g := by
  have hi (h : C(ℝ, ℝ)) : IntegrableOn (fun x => max (h x) 0) (Icc 0 S) :=
    (h.continuous.max continuous_const).integrableOn_Icc
  unfold part
  rw [← integral_add (hi f) (hi g)]
  refine integral_mono (hi (f+g)) ((hi f).add (hi g)) ?_
  intro x
  exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _))

lemma cost_scale (S C t : ℝ) (ht : 0 < t) (x : E) :
    cost S C (t • x) = t * cost S C x := by
  simp only [cost, Pi.smul_apply, part_scale _ _ ht]
  ring

lemma cost_sub (S C : ℝ) (hC : 0 ≤ C) (x y : E) :
    cost S C (x + y) ≤ cost S C x + cost S C y := by
  unfold cost
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [add_add_add_comm]
  exact add_le_add (part_sub _ _ _) (part_sub _ _ _)

lemma cost_zero (S C : ℝ) (f : E) (hf : f ∈ cone S) : cost S C (-f) = 0 := by
  have hp : ∀ i, part S ((-f) i) = 0 := by
    intro i
    unfold part
    calc
      _ = ∫ _ in Icc (0:ℝ) S, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact max_eq_right (neg_nonpos.mpr (hf i x hx))
      _ = 0 := by simp
  rw [cost, hp, hp, add_zero, mul_zero]

lemma extend (S C : ℝ) (hC : 0 ≤ C) (a : ℕ → ℝ) (ac : Prop)
    (hpos : ∀ q : coeffs, synthesis q ∈ cone S → 0 ≤ objective a q)
    (hdom : ac → ∀ q : coeffs, objective a q ≤ cost S C (synthesis q)) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ q, g (synthesis q) = objective a q) ∧
      (∀ x ∈ cone S, 0 ≤ g x) ∧ (ac → ∀ x, g x ≤ cost S C x) := by
  obtain ⟨f,hf⟩ := factor_objective a S hpos
  let p : E →ₗ.[ℝ] ℝ := ⟨synthesis.range, f⟩
  have hrep (x : p.domain) : ∃ q, synthesis q = x.val ∧ p x = objective a q := by
    obtain ⟨q,hq⟩ := x.property
    refine ⟨q,hq,?_⟩
    have he : (x : synthesis.range) = synthesis.rangeRestrict q := Subtype.ext hq.symm
    change f x = objective a q
    rw [he]
    exact hf q
  have hagr (g : E →ₗ[ℝ] ℝ) (hg : ∀ x : p.domain, g x = p x) :
      ∀ q, g (synthesis q) = objective a q :=
    fun q => (hg (synthesis.rangeRestrict q)).trans (hf q)
  by_cases h : ac
  · obtain ⟨g,hg,hg'⟩ := exists_extension_of_le_sublinear p (cost S C)
      (cost_scale S C) (cost_sub S C hC) (by
        intro x
        obtain ⟨q,hq,hx⟩ := hrep x
        rw [hx, ← hq]
        exact hdom h q)
    refine ⟨g,hagr g hg, ?_, fun _ => hg'⟩
    intro x hx
    have := hg' (-x)
    rwa [map_neg, cost_zero S C x hx, neg_nonpos] at this
  · obtain ⟨g,hg,hg'⟩ := riesz_extension (cone S) p (by
        intro x hx
        obtain ⟨q,hq,hxq⟩ := hrep x
        rw [hxq]
        exact hpos q (hq.symm ▸ hx)) (by
        intro y
        obtain ⟨q,hq⟩ := enough_modes S y
        exact ⟨synthesis.rangeRestrict q,hq⟩)
    exact ⟨g,hagr g hg,hg',fun he => (h he).elim⟩

abbrev V := C(ℝ, ℝ)

def positive (S : ℝ) (g : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ f, (∀ s ∈ Icc 0 S, 0 ≤ f s) → 0 ≤ g f

abbrev Test (S : ℝ) := CompactlySupportedContinuousMap (Icc (0:ℝ) S) ℝ

def lift {S : ℝ} (hS : 0 ≤ S) : Test S →ₗ[ℝ] V where
  toFun f := ⟨fun x => f (projIcc 0 S hS x), f.toContinuousMap.continuous.comp continuous_projIcc⟩
  map_add' f g := by ext; rfl
  map_smul' t f := by ext; rfl

lemma positive_congr {S : ℝ} {g : V →ₗ[ℝ] ℝ} (hg : positive S g)
    (f k : V) (he : ∀ x ∈ Icc 0 S, f x = k x) : g f = g k := by
  apply le_antisymm
  · rw [← sub_nonneg, ← map_sub]
    apply hg
    intro x hx
    change 0 ≤ k x - f x
    rw [he x hx, sub_self]
  · rw [← sub_nonneg, ← map_sub]
    apply hg
    intro x hx
    change 0 ≤ f x - k x
    rw [he x hx, sub_self]

/-- Use the compact interval for representation, then return the measure on
the whole line, including both endpoint atoms. -/
lemma represent {S : ℝ} (hS : 0 ≤ S) (g : V →ₗ[ℝ] ℝ) (hg : positive S g) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 S)ᶜ = 0 ∧
      ∀ f : V, (∫ x, f x ∂μ) = g f := by
  let Λ : Test S →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (g.comp (lift hS)) (by
    intro f hf
    exact hg _ (fun x _ => hf (projIcc 0 S hS x)))
  let ν := RealRMK.rieszMeasure Λ
  have : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  let co : Icc (0:ℝ) S → ℝ := Subtype.val
  have hm : Measurable co := measurable_subtype_coe
  refine ⟨ν.map co, inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hm measurableSet_Icc.compl]
    have he : co ⁻¹' (Icc 0 S)ᶜ = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx x.property
    rw [he, measure_empty]
  · intro f
    let k : Test S := ⟨f.restrict (Icc 0 S), HasCompactSupport.of_compactSpace _⟩
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    change (∫ x, k x ∂RealRMK.rieszMeasure Λ) = g f
    rw [RealRMK.integral_rieszMeasure]
    change g (lift hS k) = g f
    apply positive_congr hg
    intro x hx
    change f (projIcc 0 S hS x).val = f x
    rw [projIcc_of_mem hS hx]

def constantInput (S C : ℝ) : V →ₗ[ℝ] ℝ where
  toFun f := C * ∫ x in Icc 0 S, f x
  map_add' f g := by
    change C * (∫ x in Icc 0 S, f x + g x) = _
    rw [integral_add f.continuous.integrableOn_Icc g.continuous.integrableOn_Icc, mul_add]
  map_smul' t f := by
    change C * (∫ x in Icc 0 S, t * f x) = t * (C * ∫ x in Icc 0 S, f x)
    rw [integral_const_mul]
    ring

/-- The complementary input represents the difference between the density
ceiling and the chosen positive functional. -/
lemma dominated {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (g : V →ₗ[ℝ] ℝ)
    (hdom : ∀ f, g f ≤ C * part S f)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ f : V, (∫ x, f x ∂μ) = g f) :
    μ.AbsolutelyContinuous volume := by
  have hp : positive S (constantInput S C - g) := by
    intro f hf
    rw [LinearMap.sub_apply, sub_nonneg]
    have he : part S f = ∫ x in Icc 0 S, f x := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact max_eq_left (hf x hx)
    have h := hdom f
    rw [he] at h
    exact h
  obtain ⟨ν, hν, -, hνg⟩ := represent hS _ hp
  have heq : μ + ν = ENNReal.ofReal C • volume.restrict (Icc 0 S) := by
    have : IsFiniteMeasure (ENNReal.ofReal C • volume.restrict (Icc 0 S)) := by
      constructor
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top isCompact_Icc.measure_lt_top
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    rw [integral_add_measure f.integrable f.integrable, integral_smul_measure,
      ENNReal.toReal_ofReal hC, smul_eq_mul]
    change (∫ x, f.toContinuousMap x ∂μ) + (∫ x, f.toContinuousMap x ∂ν) =
      constantInput S C f.toContinuousMap
    rw [hμ f.toContinuousMap, hνg f.toContinuousMap, LinearMap.sub_apply]
    ring
  intro s hs
  have hz : (volume.restrict (Icc (0:ℝ) S)) s = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self s).trans hs.le)
  have ha := congrArg (fun m : Measure ℝ => m s) heq
  simp only [add_apply, smul_apply, hz, smul_zero] at ha
  exact (add_eq_zero.mp ha).1

def atSide (i : Bool) : V →ₗ[ℝ] E where
  toFun f j := if i = j then f else 0
  map_add' f g := by ext j; by_cases h : i = j <;> simp [h]
  map_smul' t f := by ext j; by_cases h : i = j <;> simp [h]

lemma atSide_pos (S : ℝ) (i : Bool) (f : V) (hf : ∀ s ∈ Icc 0 S, 0 ≤ f s) :
    atSide i f ∈ cone S := by
  intro j s hs
  change 0 ≤ (if i = j then f else (0 : V)) s
  split
  · exact hf s hs
  · exact le_rfl

lemma atSide_cost (S C : ℝ) (i : Bool) (f : V) :
    cost S C (atSide i f) = C * part S f := by
  have h0 : part S 0 = 0 := by simp [part]
  cases i <;> simp [cost, atSide, h0]

lemma side_measure {S C : ℝ} (hS : 0 ≤ S) (hC : 0 ≤ C) (ac : Prop)
    (g : E →ₗ[ℝ] ℝ) (hpos : ∀ x ∈ cone S, 0 ≤ g x)
    (hdom : ac → ∀ x, g x ≤ cost S C x) (i : Bool) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Icc 0 S)ᶜ = 0 ∧
      (∀ f : V, (∫ x, f x ∂μ) = g (atSide i f)) ∧ (ac → μ.AbsolutelyContinuous volume) := by
  obtain ⟨μ,hμ,hμs,hg⟩ := represent hS (g.comp (atSide i))
    (fun f hf => hpos _ (atSide_pos S i f hf))
  refine ⟨μ,hμ,hμs,hg,fun h => dominated hS hC (g.comp (atSide i)) ?_ hg⟩
  intro f
  rw [← atSide_cost S C i f]
  exact hdom h _

def modeFun (n : ℕ) : V := ⟨φ n, by unfold φ; fun_prop⟩

lemma split_mode (n : ℕ) (hn : 0 < n) :
    synthesis (mode n hn) = atSide false (modeFun n) + sign n • atSide true (modeFun n) := by
  ext i s
  rw [synthesis_mode]
  cases i <;> simp [wave, atSide, modeFun]
end Dual

theorem realize {c S : ℝ} {b : ℕ → ℝ} (hS : 0 ≤ S) (ac : Prop) (C : ℝ) (hC : 0 ≤ C)
    (hpos : ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
      (∀ i : Bool, ∀ s ∈ Icc 0 S, 0 ≤ poly q i s) → 0 ≤ pair q (rhs c b S))
    (hdom : ac → ∀ q : ℕ → ℝ, (Function.support q).Finite → q 0 = 0 →
      pair q (rhs c b S) ≤ C * ((∫ s in Icc (0:ℝ) S, max (poly q false s) 0) +
        (∫ s in Icc (0:ℝ) S, max (poly q true s) 0))) :
    ∃ μ, Feasible c b S μ ∧ (ac → ∀ i, (μ i).AbsolutelyContinuous volume) := by
  obtain ⟨g,he,hg,hgb⟩ := Dual.extend S C hC (rhs c b S) ac
    (fun q hq => hpos q.val q.property.1 q.property.2 hq)
    (fun h q => hdom h q.val q.property.1 q.property.2)
  choose μ hμ hsupport hrep habs using Dual.side_measure hS hC ac g hg hgb
  refine ⟨μ, ⟨fun i => ⟨hμ i,hsupport i⟩, ?_⟩, fun h i => habs i h⟩
  intro n hn
  change (∫ s, Dual.modeFun n s ∂μ false) + sign n * (∫ s, Dual.modeFun n s ∂μ true) =
    rhs c b S n
  rw [hrep false, hrep true]
  have hm := he (Dual.mode n hn)
  rw [Dual.split_mode, map_add, map_smul, smul_eq_mul, Dual.objective_mode] at hm
  exact hm
end HeatBoundary
