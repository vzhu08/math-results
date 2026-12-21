import AstraLive.Normalize

open Finset Real Filter Topology
namespace SparseHits

theorem lift_iter {f : ℕ → ℝ} {t : ℝ} :
    Tendsto (fun z => f z.2) iter (𝓝 t) ↔ Tendsto f atTop (𝓝 t) := by
  simp only [tendsto_iff_forall_eventually_mem, iter, eventually_curry_iff, eventually_const]

def Upper (f : ℕ × ℕ → ℝ) (t : ℝ) : Prop :=
  ∀ b > t, ∀ᶠ z in iter, f z < b

/-- The truncation index may depend on L, since n tends to infinity first. -/
theorem upper_clip {f : ℕ → ℕ → ℝ} {t m : ℝ} (p : ℕ)
    (h : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (poi t k)))
    (hm : ∀ K, clip (poi t) K p ≤ m)
    (u : ℕ × ℕ → ℝ) (C : ℕ → ℝ)
    (hu : ∀ z : ℕ × ℕ, ∀ K : ℕ, 0 < K → u z ≤ clip (f z.2) K p + C z.1 / K) :
    Upper u m := by
  intro b hb
  rw [iter, eventually_curry_iff]
  refine Eventually.of_forall fun L => ?_
  have lim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (C L)
  obtain ⟨K,hK,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (lim.eventually (gt_mem_nhds (sub_pos.mpr hb)))).exists
  have hlim := (clip_lim h K p).add_const (C L / (K:ℝ))
  have small : clip (poi t) K p + C L / K < b := by linarith [hm K]
  exact (hlim.eventually (gt_mem_nhds small)).mono fun n h' => (hu (L,n) K hK).trans_lt h'

theorem small_abs {α : Type} {F : Filter α} {f g : α → ℝ}
    (h : ∀ᶠ a in F, |f a| ≤ g a) (hg : Tendsto g F (𝓝 0)) :
    Tendsto f F (𝓝 0) := by
  have lo := hg.neg
  rw [neg_zero] at lo
  exact lo.squeeze' hg (h.mono fun _ h' => (abs_le.mp h').1)
    (h.mono fun _ h' => (abs_le.mp h').2)

theorem transfer {α : Type} {F : Filter α} (P : α → ℕ → ℝ) (m v d : α → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hm : Tendsto m F (𝓝 t)) (hv : Tendsto v F (𝓝 t))
    (hd : Tendsto d F (𝓝 0)) (hp : ∀ a k, 0 ≤ P a k)
    (hpart : ∀ a N, (∑ k ∈ range N, P a k) ≤ 1)
    (h : ∀ᶠ a in F, exp (-m a / (1 - d a)) ≤ P a 0 ∧
        ∀ k : ℕ, |((k:ℝ)+1) * P a (k+1) - m a * P a k| ≤
          v a - m a + 2*d a*m a) :
    ∀ k, Tendsto (fun a => P a k) F (𝓝 (poi t k)) := by
  refine from_recurrence P t ht hpart ?_ ?_
  · intro b hb
    have hlim := (hm.neg.div (hd.const_sub 1) (by norm_num)).rexp
    rw [sub_zero, div_one] at hlim
    filter_upwards [h,hlim.eventually_const_lt hb] with a ha hb'
    exact hb'.trans_le ha.1
  intro k
  have lim := ((hv.sub hm).add ((hd.const_mul 2).mul hm)).add ((hm.sub_const t).abs)
  simp only [sub_self, mul_zero, zero_mul, add_zero, abs_zero] at lim
  apply small_abs _ lim
  filter_upwards [h] with a ha
  have hu : P a k ≤ 1 := le_trans
    (single_le_sum (f := P a) (fun i _ => hp a i) (mem_range.mpr (Nat.lt_succ_self k)))
    (hpart a (k+1))
  have hh := abs_le.mp (ha.2 k)
  have e : |(m a - t)*P a k| ≤ |m a-t| := by
    rw [abs_mul,abs_of_nonneg (hp a k)]
    exact mul_le_of_le_one_right (abs_nonneg _) hu
  exact abs_le.mpr ⟨by linarith [(abs_le.mp e).1], by linarith [(abs_le.mp e).2]⟩

end SparseHits
