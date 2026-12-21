import AstraLive.RealCut
import AstraLive.Criterion

open Finset Filter Topology RangeTest
namespace SparseHits

private theorem interpolate (f : ℝ → ℕ → ℝ) (hf : ∀ n, Monotone fun L => f L n)
    {c : ℝ} (h : Tendsto (fun z => f z.1 z.2) iter (𝓝 c)) :
    Tendsto (fun z => f z.1 z.2) iterReal (𝓝 c) := by
  rw [tendsto_order] at h ⊢
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := (eventually_curry_iff.mp (h.1 a ha)).exists
    rw [iterReal,eventually_curry_iff]
    filter_upwards [eventually_ge_atTop (k:ℝ)] with L hl
    exact hk.mono fun n hn => hn.trans_le (hf n hl)
  · intro b hb
    obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_curry_iff.mp (h.2 b hb))
    rw [iterReal,eventually_curry_iff]
    filter_upwards [eventually_ge_atTop (k:ℝ)] with L hl
    have hl' := Nat.le_ceil L
    exact (hk ⌈L⌉₊ (Nat.cast_le.mp (hl.trans hl'))).mono fun n hn =>
      lt_of_le_of_lt (hf n hl') hn

private theorem decompose {α : Type} (F : Filter α) (m q b : α → ℝ) (t : ℝ)
    (hn : ∀ z, 0 ≤ b z) :
    Tendsto (fun z => |m z-t| + |q z - (m z)^2 - t| + b z) F (𝓝 0) ↔
    Tendsto m F (𝓝 t) ∧ Tendsto q F (𝓝 (t+t^2)) ∧ Tendsto b F (𝓝 0) := by
  constructor
  · intro h
    have a : Tendsto m F (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
        fun z => by rw [Real.norm_eq_abs]; linarith [hn z,abs_nonneg (q z-(m z)^2-t)]) h
    have u : Tendsto (fun z => q z - (m z)^2) F (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall
        fun z => by rw [Real.norm_eq_abs]; linarith [hn z,abs_nonneg (m z-t)]) h
    refine ⟨a, (u.add (a.pow 2)).congr' (Eventually.of_forall fun z => sub_add_cancel _ _), ?_⟩
    exact squeeze_zero' (Eventually.of_forall hn)
      (Eventually.of_forall fun z => le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))) h
  · rintro ⟨a,u,c⟩
    have v := u.sub (a.pow 2)
    rw [add_sub_cancel_right] at v
    simpa only [sub_self,abs_zero,add_zero] using
      (((a.sub_const t).abs.add (v.sub_const t).abs).add c)

private theorem grow (s : Sample) {a b : ℝ} (hab : a ≤ b) :
    s.mean (s.keepReal a) ≤ s.mean (s.keepReal b) ∧
    s.moment (s.keepReal a) 2 ≤ s.moment (s.keepReal b) 2 ∧
    s.bad (s.keepReal a) ≤ s.bad (s.keepReal b) := by
  classical
  have sub : s.keepReal a ⊆ s.keepReal b := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, fun S hS hs => (h S hS hs).trans
      (mul_le_mul_of_nonneg_right hab (prob_nn s.lo _))⟩
  refine ⟨sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => prob_nn s.lo _), ?_, ?_⟩
  · apply avg_mono s.lo s.hi
    intro x
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))) _
  · apply hasSum_le _ (CompareAux.hasBad s _ (filter_subset _ _))
      (CompareAux.hasBad s _ (filter_subset _ _))
    intro x
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))) (s.nonneg x)

private theorem pass (m q b : ℝ → ℕ → ℝ) (t : ℝ) (nn : ∀ L n, 0 ≤ b L n)
    (hm : ∀ n, Monotone fun L => m L n)
    (hq : ∀ n, Monotone fun L => q L n)
    (hb : ∀ n, Monotone fun L => b L n) :
    Tendsto (fun z => |m z.1 z.2 - t| + |q z.1 z.2 - (m z.1 z.2)^2 - t| + b z.1 z.2)
      iter (𝓝 0) ↔
    Tendsto (fun z => |m z.1 z.2 - t| + |q z.1 z.2 - (m z.1 z.2)^2 - t| + b z.1 z.2)
      iterReal (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨a,c,e⟩ := (decompose iter (fun z => m z.1 z.2) (fun z => q z.1 z.2)
      (fun z => b z.1 z.2) t (fun z => nn z.1 z.2)).mp h
    exact (decompose iterReal (fun z => m z.1 z.2) (fun z => q z.1 z.2)
      (fun z => b z.1 z.2) t (fun z => nn z.1 z.2)).mpr
      ⟨interpolate m hm a,
       interpolate q hq c,
       interpolate b hb e⟩
  · intro h
    rw [tendsto_iff_forall_eventually_mem] at h ⊢
    intro u hu
    exact eventually_curry_iff.mpr (tendsto_natCast_atTop_atTop.eventually
      (eventually_curry_iff.mp (h u hu)))

theorem truncation_real (s : ℕ → Sample) (R : ℕ) (M t : ℝ) (ht : 0 ≤ t)
    (hr : ∀ n, ∀ i ∈ (s n).I, ((s n).B i).card ≤ R)
    (hm : ∀ n, (s n).mean (s n).I ≤ M)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hq : ∀ n, ∀ i ∈ (s n).I, (s n).q i ≤ δ n) :
    (∀ k, Tendsto (fun n => (s n).pmf k) atTop (𝓝 (poi t k))) ↔
    Tendsto (fun z : ℝ × ℕ =>
      let g := s z.2
      let J := g.keepReal z.1
      |g.mean J - t| + |g.var J - t| + g.bad J) iterReal (𝓝 0) := by
  exact (truncation s R M t ht hr hm δ hδ hq).trans
    (pass (fun L n => (s n).mean ((s n).keepReal L))
      (fun L n => (s n).moment ((s n).keepReal L) 2)
      (fun L n => (s n).bad ((s n).keepReal L)) t
      (fun L n => tsum_nonneg fun a => mul_nonneg ((s n).nonneg a) (Nat.cast_nonneg _))
      (fun n _ _ h => (grow (s n) h).1)
      (fun n _ _ h => (grow (s n) h).2.1)
      (fun n _ _ h => (grow (s n) h).2.2))

end SparseHits
