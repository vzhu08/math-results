import AstraLive.Separate
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary

namespace Sep

variable {c T U : ℝ} {B b q a : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {S : ℕ → ℝ}

lemma damp_limit (hb : Bound B) (hr : ∀ k n, |r k n| ≤ B n)
    (hlim : ∀ n, Tendsto (fun k => r k n) atTop (𝓝 (q n)))
    {M : ℝ} (ha : ∀ n, |a n| ≤ M) (hu : 0 < U) (ht : Tendsto S atTop (𝓝 U)) :
    Tendsto (fun k => damp (r k) a (S k)) atTop (𝓝 (damp q a U)) := by
  unfold damp
  apply tendsto_tsum_of_dominated_convergence ((hb.2 _ (half_pos hu)).mul_right M)
  · intro n
    exact ((hlim n).mul tendsto_const_nhds).mul (((phi_cont n).tendsto _).comp ht)
  · filter_upwards [ht.eventually_const_le (half_lt_self hu)] with k hk n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (phi_pos _ _)]
    calc
      _ ≤ B n * M * φ n (U/2) :=
        mul_le_mul (mul_le_mul (hr k n) (ha n) (abs_nonneg _) (hb.1 n)) (phi_anti n hk)
          (phi_pos _ _).le (mul_nonneg (hb.1 n) ((abs_nonneg _).trans (ha n)))
      _ = _ := by ring

lemma Family.poly_limit (H : Family c T b B q S r) (i : Bool) {u : ℕ → ℝ}
    (hu : 0 < U) (ht : Tendsto u atTop (𝓝 U)) :
    Tendsto (fun k => poly (r k) i (u k)) atTop (𝓝 (poly q i U)) := by
  have hs (n : ℕ) : |if i then sign n else (1 : ℝ)| ≤ 1 := by cases i <;> simp [sign]
  simpa only [damp, poly, mul_comm (r _ _), mul_comm (q _)] using
    damp_limit H.bound (fun k => (H.test k).bd) H.lim hs hu ht

lemma Family.nonneg (H : Family c T b B q S r) (i : Bool) (u : ℝ) (hu : u ∈ Ioc 0 T) :
    0 ≤ poly q i u := by
  have ht : Tendsto (fun k => min u (S k)) atTop (𝓝 u) := by
    simpa only [min_eq_left hu.2] using (tendsto_const_nhds (x := u)).min H.time
  apply ge_of_tendsto (H.poly_limit i hu.1 ht)
  exact Eventually.of_forall fun k => (H.test k).nonneg i _
    ⟨le_min hu.1.le ((half_pos H.pos).le.trans (H.left k)), min_le_right _ _⟩

lemma Family.not_zero (H : Family c T b B q S r) (hc : 0 < c)
    {M : ℝ} (ha : ∀ n : ℕ, 0 < n → |rhs c b 0 n| ≤ M) : ∃ n, q n ≠ 0 := by
  by_contra! hq
  have hbd : ∀ n, |rhs c b 0 n| ≤ max |rhs c b 0 0| M := by
    intro n
    cases n with
    | zero => exact le_max_left _ _
    | succ n => exact (ha _ (Nat.succ_pos n)).trans (le_max_right _ _)
  have h := damp_limit H.bound (fun k => (H.test k).bd) H.lim hbd H.pos H.time
  have hz : damp q (rhs c b 0) T = 0 := by simp [damp, hq]
  rw [hz] at h
  have hn : c + 0 ≤ 0 := by
    apply le_of_tendsto ((tendsto_const_nhds (x := c)).add h)
    refine Eventually.of_forall fun k => ?_
    have e := (H.test k).sep
    rw [steady (H.test k).fin (H.test k).zero ((half_pos H.pos).le.trans (H.left k)),
      (H.test k).norm, mul_one] at e
    exact e.le
  linarith

lemma Family.gap (H : Family c T b B q S r) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun k => damp (r k) b (S k) - damp (r k) b T) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := hb.norm.bddAbove_range
  have ha (n) : |b n| ≤ M := by rw [← Real.norm_eq_abs]; exact hM (mem_range_self _)
  have h := damp_limit H.bound (fun k => (H.test k).bd) H.lim ha H.pos H.time
  have h' := damp_limit H.bound (fun k => (H.test k).bd) H.lim ha H.pos
    (tendsto_const_nhds (x := T))
  simpa using h.sub h'

end Sep
end HeatBoundary
