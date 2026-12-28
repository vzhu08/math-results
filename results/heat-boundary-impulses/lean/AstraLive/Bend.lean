import AstraLive.Mesh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh

namespace Bend

variable {N : ℕ}

-- The normalized derivative of this sparse family has the same form, with a+1.
def deg (a m : ℕ) : ℕ := m ^ 2 + 2*a*m
def fam (a : ℕ) (q : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i, q i * x ^ deg a i.val
def lower (a : ℕ) (q : Fin (N+1) → ℝ) (i : Fin N) : ℝ :=
  q i.succ * deg a (i.val+1)

lemma cont (a : ℕ) (q : Fin N → ℝ) : Continuous (fam a q) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (continuous_id.pow _))

lemma first (q : Fin N → ℝ) : ev N q = fam 1 q := by
  funext x
  apply Finset.sum_congr rfl
  intro i _
  rw [show (i.val + 1)^2 - 1 = deg 1 i.val by
    rw [show (i.val + 1)^2 = deg 1 i.val + 1 by unfold deg; ring, Nat.add_sub_cancel]]

lemma differentiate (a : ℕ) (q : Fin (N+1) → ℝ) (x : ℝ) :
    HasDerivAt (fam a q) (x^(2*a) * fam (a+1) (lower a q) x) x := by
  have h : HasDerivAt (fam a q)
      (∑ i, q i * ((deg a i.val : ℝ) * x ^ (deg a i.val - 1))) x :=
    HasDerivAt.fun_sum (A := fun i z => q i * z ^ deg a i.val)
      (fun i _ => (hasDerivAt_pow _ _).const_mul _)
  apply h.congr_deriv
  rw [Fin.sum_univ_succ, Fin.val_zero, show deg a 0 = 0 by simp [deg], Nat.cast_zero,
    zero_mul, mul_zero, zero_add, fam, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ, show deg a (i.val+1) - 1 = 2*a + deg (a+1) i.val by
    rw [show deg a (i.val+1) = 2*a + deg (a+1) i.val + 1 by unfold deg; ring,
      Nat.add_sub_cancel], pow_add]
  unfold lower
  ring

lemma factor_nonneg (x : ℝ) (a : ℕ) : 0 ≤ x ^ (2*a) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

lemma signed_slope {f g : ℝ → ℝ} {a : ℕ}
    (hd : ∀ x, HasDerivAt f (x^(2*a) * g x) x)
    {u v w : ℝ} (huv : u < v) (h : 0 < w * (f v - f u)) :
    ∃ z ∈ Ioo u v, 0 < w * g z := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope f (fun x => x^(2*a) * g x)
    huv hf.continuousOn (fun x _ => hd x)
  refine ⟨z, hz, ?_⟩
  have hm : 0 < z^(2*a) * (w * g z) := by
    rw [mul_left_comm, he, ← mul_div_assoc]
    exact div_pos h (sub_pos.mpr huv)
  exact pos_of_mul_pos_right hm (factor_nonneg z a)

lemma crossing {g : ℝ → ℝ} (hg : Continuous g) {x y w : ℝ} (h : x < y)
    (hx : 0 < w * g x) (hy : 0 < (-w) * g y) :
    ∃ z ∈ Ioo x y, g z = 0 := by
  have hc : Continuous (fun s => w * g s) := continuous_const.mul hg
  have h' : w * g y < 0 := by linarith
  obtain ⟨z, hz, he⟩ := intermediate_value_Ioo' h.le hc.continuousOn
    (show 0 ∈ Ioo (w*g y) (w*g x) from ⟨h', hx⟩)
  exact ⟨z, hz, (mul_eq_zero.mp he).resolve_left (by intro hw; simp [hw] at hx)⟩

-- An ordinary Rolle point at zero may be killed by the even power alone.
-- Opposite strict slopes on either side of a non-level point avoid that issue.
lemma divided_rolle {f g : ℝ → ℝ} {a : ℕ}
    (hd : ∀ x, HasDerivAt f (x^(2*a) * g x) x) (hg : Continuous g)
    {u v : ℝ} (huv : u < v) (h : f u = f v) :
    ∃ z ∈ Ioo u v, g z = 0 := by
  by_cases hconst : ∀ x ∈ Ioo u v, f x = f u
  · obtain ⟨y, hy, hy'⟩ := exists_between huv
    obtain ⟨z, hz, hz'⟩ := exists_between hy
    have hpt : ∃ x ∈ Ioo u v, x ≠ 0 := by
      by_cases h0 : y = 0
      · exact ⟨z, ⟨hz, hz'.trans hy'⟩, by linarith⟩
      · exact ⟨y, ⟨hy, hy'⟩, h0⟩
    obtain ⟨x, hx, hx'⟩ := hpt
    have heq : f =ᶠ[𝓝 x] fun _ => f u :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hx) hconst
    have he := (hd x).unique ((hasDerivAt_const x (f u)).congr_of_eventuallyEq heq)
    exact ⟨x, hx, (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx')⟩
  push Not at hconst
  obtain ⟨t, ht, ht'⟩ := hconst
  have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr ht')
  obtain ⟨x, hx, hx'⟩ := signed_slope hd ht.1 (w := f t - f u) (by nlinarith)
  obtain ⟨y, hy, hy'⟩ := signed_slope hd ht.2 (w := -(f t - f u)) (by rw [← h]; nlinarith)
  obtain ⟨z, hz, hz'⟩ := crossing hg (hx.2.trans hy.1) hx' hy'
  exact ⟨z, ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩, hz'⟩


lemma interlace {x : Fin (N+1) → ℝ} (hx : StrictMono x) {g : ℝ → ℝ}
    (h : ∀ i : Fin N, ∃ z ∈ Ioo (x i.castSucc) (x i.succ), g z = 0) :
    ∃ z : Fin N → ℝ, StrictMono z ∧ ∀ i, g (z i) = 0 := by
  choose z hz hg using h
  refine ⟨z, ?_, hg⟩
  intro i j hij
  have hs : i.succ ≤ j.castSucc := by
    change i.val + 1 ≤ j.val
    exact hij
  exact (hz i).2.trans_le ((hx.monotone hs).trans (hz j).1.le)

lemma unisolvent (a : ℕ) (x : Fin N → ℝ) (hx : StrictMono x) (q : Fin N → ℝ)
    (h : ∀ i, fam a q (x i) = 0) : q = 0 := by
  induction N generalizing a with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ N ih =>
    have hder := differentiate a q
    obtain ⟨z, hz, hzero⟩ := interlace hx (fun i =>
      divided_rolle hder (cont _ _) (hx Fin.castSucc_lt_succ)
        ((h i.castSucc).trans (h i.succ).symm))
    have H := ih (a+1) z hz (lower a q) hzero
    have hs (i : Fin N) : q i.succ = 0 := by
      have H' : q i.succ * (deg a (i.val+1) : ℝ) = 0 := congrFun H i
      have hp : 0 < (deg a (i.val+1) : ℝ) := by unfold deg; positivity
      exact (mul_eq_zero.mp H').resolve_right hp.ne'
    funext i
    refine Fin.cases ?_ hs i
    have hz := h 0
    rw [fam, Fin.sum_univ_succ] at hz
    simpa [hs, deg] using hz

lemma no_alt {q : Fin N → ℝ} {a : ℕ} {x w : Fin (N+1) → ℝ} (hx : StrictMono x)
    (hw : ∀ i : Fin N, w i.succ = -w i.castSucc)
    (hs : ∀ i, 0 < w i * fam a q (x i)) : False := by
  have hc := cont a q
  obtain ⟨z, hz, hzero⟩ := interlace hx (fun i =>
    crossing hc (hx Fin.castSucc_lt_succ) (hs i.castSucc) (by rw [← hw]; exact hs i.succ))
  have hq := unisolvent a z hz q hzero
  have h := hs 0
  simp [hq, fam] at h

def inner (x : Fin N → ℝ) (t : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => x i < x j ∧ x j < t)

def orient (x : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  (-1 : ℝ) ^ (inner x t i).card

lemma mem_inner {x : Fin N → ℝ} {t : ℝ} {i j : Fin N} :
    j ∈ inner x t i ↔ x i < x j ∧ x j < t := by simp [inner]

lemma next_orient {x : Fin N → ℝ} {i j : Fin N} {t : ℝ}
    (hx : Function.Injective x) (hij : x i < x j) (hjt : x j < t)
    (hadj : ∀ k, x i < x k → x j ≤ x k) :
    orient x t i = -orient x t j := by
  have H : inner x t i = insert j (inner x t j) := by
    ext k
    rw [Finset.mem_insert, mem_inner, mem_inner]
    constructor
    · rintro ⟨hk, hk'⟩
      rcases (hadj k hk).eq_or_lt with he | he
      · exact Or.inl (hx he.symm)
      · exact Or.inr ⟨he, hk'⟩
    rintro (rfl | ⟨hk, hk'⟩)
    · exact ⟨hij, hjt⟩
    exact ⟨hij.trans hk, hk'⟩
  unfold orient
  rw [H, Finset.card_insert_of_notMem (by simp [inner]), pow_succ]
  ring

lemma last_orient {x : Fin N → ℝ} {i : Fin N} {t : ℝ}
    (h : ∀ k, x i < x k → t ≤ x k) :
    orient x t i = 1 := by
  have H : inner x t i = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact (not_lt.mpr (h k (mem_inner.mp hk).1)) (mem_inner.mp hk).2
  simp [orient, H]


def Slope (f g : ℝ → ℝ) : Prop :=
  ∀ u v w : ℝ, u < v → 0 < w * (f v - f u) → ∃ z ∈ Ioo u v, 0 < w * g z

lemma reflect {f g : ℝ → ℝ} (h : Slope f g) :
    Slope (fun z => f (-z)) (fun z => -g (-z)) := by
  intro u v w huv hw
  obtain ⟨z, hz, hz'⟩ := h (-v) (-u) (-w) (neg_lt_neg huv) (by dsimp at hw; linarith)
  refine ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
  dsimp
  rw [neg_neg]
  linarith

-- On one side, choose an interval for each sample. The last interval
-- connects the endpoint of the gap to the presumed strict dip.
lemma left_slope {f g : ℝ → ℝ} (h : Slope f g) {x : Fin N → ℝ} (hx : Function.Injective x)
    {t b : ℝ} (ht : t < b) (hfall : f b < f t)
    (hsg : ∀ i, x i < t → 0 < orient x t i * f (x i)) (i : Fin N) (hi : x i < t) :
    ∃ z ∈ Ioo (x i) b, (∀ j, x i < x j → x j < t → z < x j) ∧
      0 < -orient x t i * g z := by
  by_cases hs : (inner x t i).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ x hs
    obtain ⟨hij, hjt⟩ := mem_inner.mp hj
    have hn : ∀ k, x i < x k → x j ≤ x k := by
      intro k hk
      rcases lt_or_ge (x k) t with hkt | hkt
      · exact hmin k (mem_inner.mpr ⟨hk, hkt⟩)
      exact hjt.le.trans hkt
    have hor := next_orient hx hij hjt hn
    have hjp := hsg j hjt
    have hip := hsg i hi
    rw [hor] at hip
    obtain ⟨z, hz, hz'⟩ := h (x i) (x j) (-orient x t i) hij (by rw [hor]; linarith)
    exact ⟨z, ⟨hz.1, hz.2.trans (hjt.trans ht)⟩,
      (fun k hk _ => hz.2.trans_le (hn k hk)), hz'⟩
  have ht' : ∀ k, x i < x k → t ≤ x k := by
    intro k hk
    exact le_of_not_gt fun hkt => hs ⟨k, mem_inner.mpr ⟨hk, hkt⟩⟩
  obtain ⟨z, hz, hz'⟩ := h t b (-orient x t i) ht (by rw [last_orient ht']; linarith)
  exact ⟨z, ⟨hi.trans hz.1, hz.2⟩,
    fun k hk hkt => False.elim ((not_lt.mpr (ht' k hk)) hkt), hz'⟩

def turn (x : Fin N → ℝ) (t v : ℝ) (i : Fin N) : ℝ :=
  if x i < t then -orient x t i else orient (-x) (-v) i

lemma alternate {x : Fin (N+1) → ℝ} (hx : StrictMono x) {t v : ℝ} (htv : t < v)
    (hside : ∀ i, x i < t ∨ v < x i) (k : Fin N) :
    turn x t v k.succ = -turn x t v k.castSucc := by
  have hk := hx (Fin.castSucc_lt_succ (i := k))
  have left (j : Fin (N+1)) (hj : x k.castSucc < x j) : x k.succ ≤ x j :=
    hx.monotone (show k.succ ≤ j from hx.lt_iff_lt.mp hj)
  have right (j : Fin (N+1)) (hj : x j < x k.succ) : x j ≤ x k.castSucc :=
    hx.monotone (show j ≤ k.castSucc from Nat.le_of_lt_succ (hx.lt_iff_lt.mp hj))
  have hi : Function.Injective (-x) := by
    intro i j he
    exact hx.injective (neg_injective he)
  unfold turn
  rcases hside k.castSucc with hl | hl
  · rw [ite_eq_left hl]
    rcases hside k.succ with hr | hr
    · rw [ite_eq_left hr, next_orient hx.injective hk hr left]
      ring
    rw [ite_eq_right (htv.trans hr).not_gt, last_orient (fun j hj => ((htv.trans hr).le.trans (left j hj))),
      last_orient (x := -x) (i := k.succ) (t := -v) (by
        intro j hj
        exact neg_le_neg ((right j (neg_lt_neg_iff.mp hj)).trans (hl.trans htv).le))]
    ring
  rw [ite_eq_right (htv.trans hl).not_gt, ite_eq_right ((htv.trans hl).trans hk).not_gt]
  exact next_orient hi (neg_lt_neg hk) (neg_lt_neg hl)
    (fun j hj => neg_le_neg (right j (neg_lt_neg_iff.mp hj)))

lemma turn_slopes {f g : ℝ → ℝ} (h : Slope f g) {x : Fin N → ℝ} (hx : StrictMono x)
    {t b v : ℝ} (ht : t < b) (hv : b < v) (ht' : f b < f t) (hv' : f b < f v)
    (hside : ∀ i, x i < t ∨ v < x i)
    (hl : ∀ i, x i < t → 0 < orient x t i * f (x i))
    (hr : ∀ i, v < x i → 0 < orient (-x) (-v) i * f (x i)) :
    ∃ z : Fin N → ℝ, StrictMono z ∧ ∀ i, 0 < turn x t v i * g (z i) := by
  have step (i : Fin N) : ∃ z : ℝ, 0 < turn x t v i * g z ∧
      (x i < t → x i < z ∧ z < b ∧ ∀ j, x i < x j → x j < t → z < x j) ∧
      (v < x i → b < z ∧ z < x i ∧ ∀ j, x j < x i → v < x j → x j < z) := by
    rcases hside i with hi | hi
    · obtain ⟨z, hz, hp, hw⟩ := left_slope h hx.injective ht ht' hl i hi
      exact ⟨z, by rw [turn, ite_eq_left hi]; exact hw, fun _ => ⟨hz.1, hz.2, hp⟩,
        fun hbad => False.elim (by linarith)⟩
    have hix : Function.Injective (-x) := fun _ _ he => hx.injective (neg_injective he)
    obtain ⟨z, hz, hp, hw⟩ := left_slope (reflect h) hix (neg_lt_neg hv)
      (by simpa using hv') (by simpa using hr) i (neg_lt_neg hi)
    refine ⟨-z, ?_, fun hbad => False.elim (by linarith), fun _ => ?_⟩
    · rw [turn, ite_eq_right (by linarith)]
      simpa using hw
    simp only [Pi.neg_apply] at hz hp
    refine ⟨by linarith [hz.2], by linarith [hz.1], ?_⟩
    intro j hj hj'
    linarith [hp j (neg_lt_neg hj) (neg_lt_neg hj')]
  choose z hz hzL hzR using step
  refine ⟨z, ?_, hz⟩
  intro i j hij
  have hxij := hx hij
  rcases hside i with hi | hi
  · rcases hside j with hj | hj
    · exact ((hzL i hi).2.2 j hxij hj).trans (hzL j hj).1
    exact (hzL i hi).2.1.trans (hzR j hj).1
  exact (hzR i hi).2.1.trans ((hzR j (hi.trans hxij)).2.2 i hxij hi)

end Bend


open Bend

theorem powers (N : ℕ) (hN : 0 < N) : Haar N ∧ NoDip N := by
  constructor
  · intro x hx q h
    rw [first] at h
    exact unisolvent 1 x hx q h
  cases N with
  | zero => exact False.elim (by omega)
  | succ n =>
    intro x q t b v hx ht hv hside hsg
    by_contra! hbad
    rw [first] at hsg hbad
    have hl (i : Fin (n+1)) (hi : x i < t) : 0 < orient x t i * fam 1 q (x i) := by
      have H := hsg i
      rw [ite_eq_left hi] at H
      exact H
    have hr (i : Fin (n+1)) (hi : v < x i) :
        0 < orient (-x) (-v) i * fam 1 q (x i) := by
      have H := hsg i
      rw [ite_eq_right (show ¬x i < t by linarith)] at H
      simpa only [orient, Bend.inner, Pi.neg_apply, neg_lt_neg_iff, and_comm] using H
    have hs : Slope (fam 1 q) (fam (1+1) (lower 1 q)) :=
      fun _ _ _ hu h => signed_slope (differentiate 1 q) hu h
    obtain ⟨z, hz, hz'⟩ := turn_slopes hs hx ht hv (lt_min_iff.mp hbad).1
      (lt_min_iff.mp hbad).2 hside hl hr
    exact no_alt hz (alternate hx (ht.trans hv) hside) hz'

end HeatBoundary.Mesh
