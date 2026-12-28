import AstraLive.Mesh
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh

namespace Quad

section Barycenter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def weights (n : ℕ) : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

lemma compact_weights (n : ℕ) : IsCompact (weights n) := by
  have hc : IsClosed (weights n) :=
    (isClosed_Ici (a := (0 : Fin n → ℝ))).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro i
  change w i ≤ 1
  rw [← hw.2]
  exact Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)

/-- Convex combinations of exactly n entries of a compact set. -/
def combos (s : Set V) (n : ℕ) : Set V :=
  (fun p : (Fin n → ℝ) × (Fin n → V) => ∑ i, p.1 i • p.2 i) ''
    (weights n ×ˢ Set.univ.pi (fun _ => s))

lemma compact_combos {s : Set V} (hs : IsCompact s) (n : ℕ) : IsCompact (combos s n) :=
  ((compact_weights n).prod
    (isCompact_univ_pi (fun _ : Fin n => hs))).image (by fun_prop)

variable [FiniteDimensional ℝ V]

/-- Carathéodory bounds the number of terms, so only finitely many compact
parameter spaces are needed, even for the empty set. -/
lemma compact_hull {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s =
      ⋃ n : Fin (Module.finrank ℝ V + 2), combos s n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hm, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e := (Fintype.equivFin ι).symm
      apply Set.mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hcard⟩, (w ∘ e, z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw _).le, (e.sum_comp w).trans hm⟩,
          fun i _ => hz ⟨e i, rfl⟩⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hx
      obtain ⟨n, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i trivial) rfl
  rw [he]
  exact isCompact_iUnion (fun _ => compact_combos hs _)


lemma finite_integral {E : Set ℝ} (hE : IsCompact E)
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ Eᶜ = 0)
    (F : ℝ → V) (hF : Continuous F) :
    ∃ s : Finset E, ∃ w : E → ℝ, (∀ x ∈ s, 0 ≤ w x) ∧
      ∀ L : V →L[ℝ] ℝ, (∫ x, L (F x) ∂μ) = ∑ x ∈ s, w x * L (F x) := by
  classical
  by_cases hm : μ = 0
  · subst μ
    exact ⟨∅, fun _ => 0, by simp, by simp⟩
  have : NeZero μ := ⟨hm⟩
  have ha : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr hμ
  have hi : Integrable F μ := by
    have h := (hF.continuousOn.integrableOn_compact (μ := μ) hE).integrable
    rwa [Measure.restrict_eq_self_of_ae_mem ha] at h
  let z : E → V := fun x => F x
  have hr : Set.range z = F '' E := by ext; simp [z]
  have hk : IsCompact (Set.range z) := hr.symm ▸ hE.image hF
  have hmem : ∀ᵐ x ∂μ, F x ∈ convexHull ℝ (Set.range z) :=
    ha.mono fun x hx => subset_convexHull ℝ _ ⟨⟨x,hx⟩,rfl⟩
  have h := (convex_convexHull ℝ _).average_mem (compact_hull hk).isClosed hmem hi
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s,w,hw,h1,he⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h1] at he
  refine ⟨s, fun i => μ.real univ * w i,
    fun i hi => mul_nonneg measureReal_nonneg (hw i hi), ?_⟩
  intro L
  rw [L.integral_comp_comm hi, ← measure_smul_average, ← he, Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_smul, map_smul, smul_eq_mul]

end Barycenter


variable {N : ℕ}

def mon (N : ℕ) (x : ℝ) : Fin N → ℝ := fun i => x ^ ((i.val + 1)^2 - 1)

def dot (r : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, r i * v i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

lemma sample {E : Set ℝ} (hE : IsCompact E) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ Eᶜ = 0) (q : Fin N → ℝ) :
    ∃ s : Finset E, ∃ w : E → ℝ, (∀ x ∈ s, 0 ≤ w x) ∧
      (∀ r, (∫ x, ev N r x ∂μ) = ∑ x ∈ s, w x * ev N r x) ∧
      (∫ x, |ev N q x| ∂μ) = ∑ x ∈ s, w x * |ev N q x| := by
  let F (x : ℝ) := (mon N x, |ev N q x|)
  have hF : Continuous F := by
    unfold F mon ev
    fun_prop
  obtain ⟨s,w,hw,h⟩ := finite_integral hE hμ F hF
  refine ⟨s,w,hw,?_, h (ContinuousLinearMap.snd ℝ _ _)⟩
  intro r
  exact h ((LinearMap.toContinuousLinearMap (dot r)).comp (ContinuousLinearMap.fst ℝ _ _))

lemma extend_sum {α : Type} [DecidableEq α] {s t : Finset α} (hs : s ⊆ t) (w f : α → ℝ) :
    ∑ x ∈ s, w x * f x = ∑ x ∈ t, (if x ∈ s then w x else 0) * f x := by
  simp only [ite_mul, zero_mul, ← Finset.sum_filter]
  have : t.filter (fun x => x ∈ s) = s := by
    ext x
    exact (Finset.mem_filter).trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  rw [this]


lemma difference {E : Set ℝ} (hE : IsCompact E)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0) (q : Fin N → ℝ) :
    ∃ s : Finset E, ∃ w : E → ℝ,
      (∀ r : Fin N → ℝ, (∫ x, ev N r x ∂μ) - (∫ x, ev N r x ∂ν) =
          ∑ x ∈ s, w x * ev N r x) ∧
      (∑ x ∈ s, |w x| * |ev N q x|) ≤
        (∫ x, |ev N q x| ∂μ) + (∫ x, |ev N q x| ∂ν) := by
  classical
  obtain ⟨s,w,hw,hws,hwq⟩ := sample hE hμ q
  obtain ⟨t,v,hv,hvt,hvq⟩ := sample hE hν q
  let W (x : E) := if x ∈ s then w x else 0
  let V (x : E) := if x ∈ t then v x else 0
  have hes (f : E → ℝ) : ∑ x ∈ s, w x * f x = ∑ x ∈ s ∪ t, W x * f x :=
    extend_sum Finset.subset_union_left w f
  have het (f : E → ℝ) : ∑ x ∈ t, v x * f x = ∑ x ∈ s ∪ t, V x * f x :=
    extend_sum Finset.subset_union_right v f
  refine ⟨s ∪ t, fun x => W x - V x, ?_, ?_⟩
  · intro r
    rw [hws, hvt, hes, het, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm
  · rw [hwq, hvq, hes, het, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hp : 0 ≤ W i := by unfold W; split; exact hw i ‹_›; exact le_rfl
    have hq : 0 ≤ V i := by unfold V; split; exact hv i ‹_›; exact le_rfl
    rw [← add_mul]
    have hb : |W i - V i| ≤ W i + V i := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)


section Compression
variable {ι : Type}

/-- A signed perturbation that removes cost, with at least one weight
decreasing. Flipping the perturbation is safe because all costs are nonnegative. -/
lemma relation (s : Finset ι) (v : ι → Fin N → ℝ)
    (k : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (hs : N < s.card) :
    ∃ g : ι → ℝ, ∑ i ∈ s, g i • v i = 0 ∧ 0 ≤ ∑ i ∈ s, g i * k i ∧
      ∃ i ∈ s, 0 < g i := by
  classical
  have hn : ¬ LinearIndependent ℝ (fun i : s => v i.val) := by
    intro h
    have hdim := h.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_pi, Fintype.card_fin] at hdim
    exact hs.not_ge hdim
  obtain ⟨f,hf,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let a (x : ι) := if h : x ∈ s then f ⟨x,h⟩ else 0
  have ha : ∑ j ∈ s, a j • v j = 0 := by
    rw [← Finset.sum_coe_sort]
    simpa [a] using hf
  have hpos : ∃ b : ι → ℝ, ∑ j ∈ s, b j • v j = 0 ∧ ∃ j ∈ s, 0 < b j := by
    rcases lt_or_gt_of_ne hi with h|h
    · refine ⟨fun x => -a x, ?_, i.val, i.property, ?_⟩
      · simp only [neg_smul, Finset.sum_neg_distrib, ha, neg_zero]
      · simpa [a] using h
    · exact ⟨a,ha,i.val,i.property,by simpa [a] using h⟩
  obtain ⟨b,hb,hpos⟩ := hpos
  rcases le_or_gt 0 (∑ j ∈ s, b j * k j) with h|h
  · exact ⟨b,hb,h,hpos⟩
  · refine ⟨fun x => -b x, ?_, ?_, ?_⟩
    · simp only [neg_smul, Finset.sum_neg_distrib, hb, neg_zero]
    · simp only [neg_mul, Finset.sum_neg_distrib, neg_nonneg]
      exact h.le
    · by_contra! hbad
      exact h.not_ge <| Finset.sum_nonneg fun j hj =>
        mul_nonneg (neg_nonpos.mp (hbad j hj)) (hk _)


lemma shrink (k : ι → ℝ) (hk : ∀ i, 0 ≤ k i) (v : ι → Fin N → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t : Finset ι, t.card ≤ N ∧ ∃ p : ι → ℝ, (∀ i ∈ t, 0 ≤ p i) ∧
      ∑ i ∈ t, p i • v i = ∑ i ∈ s, w i • v i ∧
      ∑ i ∈ t, p i * k i ≤ ∑ i ∈ s, w i * k i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases le_or_gt s.card N with h|h
    · exact ⟨s,h,w,hw,rfl,le_rfl⟩
    obtain ⟨g,hg,hgk,j,hj,hjp⟩ := relation s v k hk h
    let P := s.filter (fun i => 0 < g i)
    have hP : P.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hjp⟩⟩
    obtain ⟨a,ha,hmin⟩ := P.exists_min_image (fun i => w i / g i) hP
    obtain ⟨has,hga⟩ := Finset.mem_filter.mp ha
    let z := w a / g a
    have hz : 0 ≤ z := div_nonneg (hw _ has) hga.le
    let b (i : ι) := w i - z * g i
    have hzero : b a = 0 := by simp [b, z, hga.ne']
    have hb : ∀ i ∈ s.erase a, 0 ≤ b i := by
      intro i hi
      have his := Finset.mem_of_mem_erase hi
      apply sub_nonneg.mpr
      rcases le_or_gt (g i) 0 with hgi|hgi
      · exact (mul_nonpos_of_nonneg_of_nonpos hz hgi).trans (hw i his)
      · exact (le_div_iff₀ hgi).mp (hmin i (Finset.mem_filter.mpr ⟨his,hgi⟩))
    obtain ⟨t,ht,p,hp,he,hc⟩ := ih (s.erase a) (Finset.erase_ssubset has) b hb
    refine ⟨t,ht,p,hp,he.trans ?_,hc.trans ?_⟩
    · rw [Finset.sum_erase _ (by rw [hzero,zero_smul])]
      simp only [b, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
        hg, smul_zero, sub_zero]
    · rw [Finset.sum_erase _ (by rw [hzero,zero_mul])]
      simp only [b, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact sub_le_self _ (mul_nonneg hz hgk)

end Compression


def direction (t : ℝ) : ℝ := if t < 0 then -1 else 1

lemma abs_direction (t : ℝ) : |direction t| = 1 := by
  unfold direction
  split <;> simp

lemma abs_mul_direction (t : ℝ) : |t| * direction t = t := by
  unfold direction
  split
  · rw [abs_of_neg ‹_›, mul_neg_one, neg_neg]
  · rw [abs_of_nonneg (le_of_not_gt ‹_›), mul_one]

lemma compress {E : Set ℝ} (q : Fin N → ℝ) (s : Finset E) (w : E → ℝ) :
    ∃ t : Finset E, t.card ≤ N ∧ ∃ y : E → ℝ,
      (∀ r : Fin N → ℝ, ∑ x ∈ s, w x * ev N r x = ∑ x ∈ t, y x * ev N r x) ∧
      ∑ x ∈ t, |y x| * |ev N q x| ≤ ∑ x ∈ s, |w x| * |ev N q x| := by
  let v (x : E) := direction (w x) • mon N x
  let k (x : E) := |ev N q x|
  obtain ⟨t,ht,p,hp,he,hk⟩ :=
    shrink k (fun i => abs_nonneg _) v s (fun x => |w x|) (fun _ _ => abs_nonneg _)
  refine ⟨t,ht,fun x => p x * direction (w x), ?_, ?_⟩
  · intro r
    have h := congrArg (dot r) he.symm
    simp only [map_sum, v, ← mul_smul, abs_mul_direction, map_smul, smul_eq_mul] at h
    exact h
  · refine le_trans (Finset.sum_le_sum ?_) hk
    intro i hi
    rw [abs_mul, abs_direction, mul_one, abs_of_nonneg (hp i hi)]

lemma sorted_sum {E : Set ℝ} (t : Finset E) (g : E → ℝ) :
    ∑ i : Fin t.card, g (t.orderEmbOfFin rfl i) = ∑ x ∈ t, g x :=
  ((t.orderIsoOfFin rfl).toEquiv.sum_comp (fun x : t => g x.val)).trans
    (t.sum_coe_sort g)

end Quad

theorem quadrature (N : ℕ) {E : Set ℝ} (hE : IsCompact E)
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ Eᶜ = 0) (hν : ν Eᶜ = 0) (q : Fin N → ℝ) :
    ∃ m : ℕ, m ≤ N ∧ ∃ x w : Fin m → ℝ, StrictMono x ∧ (∀ i, x i ∈ E) ∧
      (∀ r : Fin N → ℝ, (∫ s, ev N r s ∂μ) - (∫ s, ev N r s ∂ν) =
          ∑ i, w i * ev N r (x i)) ∧
      (∑ i, |w i| * |ev N q (x i)|) ≤
        (∫ s, |ev N q s| ∂μ) + (∫ s, |ev N q s| ∂ν) := by
  obtain ⟨s,w,h,hcost⟩ := Quad.difference hE hμ hν q
  obtain ⟨t,ht,y,he,hk⟩ := Quad.compress q s w
  let z := t.orderEmbOfFin rfl
  refine ⟨t.card,ht,fun i => (z i).val, fun i => y (z i), ?_, fun i => (z i).property, ?_, ?_⟩
  · exact fun _ _ hij => z.strictMono hij
  · intro r
    exact ((h r).trans (he r)).trans (Quad.sorted_sum t (fun x => y x * ev N r x)).symm
  · exact (Quad.sorted_sum t (fun x => |y x| * |ev N q x|)).le.trans (hk.trans hcost)
end HeatBoundary.Mesh
