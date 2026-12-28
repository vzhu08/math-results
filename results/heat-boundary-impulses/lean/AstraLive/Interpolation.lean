import AstraLive.Mesh
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open MeasureTheory Set Filter Topology
noncomputable section
namespace HeatBoundary.Mesh
namespace Interp

variable {N : ℕ}

lemma add (r q : Fin N → ℝ) (x : ℝ) :
    ev N (r + q) x = ev N r x + ev N q x := by
  simp [ev, add_mul, Finset.sum_add_distrib]

lemma sub (r q : Fin N → ℝ) (x : ℝ) :
    ev N (r - q) x = ev N r x - ev N q x := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

lemma surj (hh : Haar N) (x : Fin N → ℝ) (hx : StrictMono x) (a : Fin N → ℝ) :
    ∃ r : Fin N → ℝ, ∀ i, ev N r (x i) = a i := by
  let A : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun r i => ev N r (x i)
      map_add' := by intro r q; ext i; exact add _ _ _
      map_smul' := by
        intro c r
        ext i
        simp [ev, Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun r hr => hh x hx r fun i => congrFun hr i
  obtain ⟨r, hr⟩ := LinearMap.surjective_of_injective hinj a
  exact ⟨r, fun i => congrFun hr i⟩

-- If any dimension is unused, a polynomial can separate b from all the nodes.
lemma full {m : ℕ} (hm : m ≤ N) (hh : Haar N) {x w : Fin m → ℝ} {D b : ℝ}
    (hx : StrictMono x) (hb : ∀ i, x i ≠ b) (hD : D ≠ 0)
    (hw : ∀ r : Fin N → ℝ, D * ev N r b = ∑ i, w i * ev N r (x i)) : m = N := by
  by_contra he
  have hlt := lt_of_le_of_ne hm he
  let S := Finset.univ.image x
  have hbS : b ∉ S := by simpa [S] using hb
  have hc : (insert b S).card ≤ N := by
    rw [Finset.card_insert_of_notMem hbS]
    simpa [S, Finset.card_image_of_injective _ hx.injective] using hlt
  obtain ⟨A, hA, hcA⟩ := Infinite.exists_superset_card_eq _ N hc
  let z := A.orderEmbOfFin hcA
  obtain ⟨r, hr⟩ := surj hh z z.strictMono (fun i => if z i = b then 1 else 0)
  have hval (y : ℝ) (hy : y ∈ insert b S) : ev N r y = if y = b then 1 else 0 := by
    have hmem : y ∈ range z := by rw [Finset.range_orderEmbOfFin]; exact hA hy
    obtain ⟨i, rfl⟩ := hmem
    exact hr i
  have hzero (i : Fin m) : ev N r (x i) = 0 := by
    rw [hval _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
    simp [hb i]
  specialize hw r
  rw [hval b (Finset.mem_insert_self _ _)] at hw
  exact hD (by simpa [hzero] using hw)

def between (x : Fin N → ℝ) (z : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => x i < x j ∧ x j < z

-- If the value at the gap is negative, each left node forces a root
-- before the next node, or before the gap when it is the last node.
lemma left_root {x : Fin N → ℝ} (hx : Function.Injective x) {f : ℝ → ℝ}
    (hf : Continuous f) {z : ℝ} (hz : f z < 0)
    (hs : ∀ i, x i < z → 0 < (-1 : ℝ) ^ (between x z i).card * f (x i))
    (i : Fin N) (hi : x i < z) :
    ∃ y, x i < y ∧ y < z ∧ f y = 0 ∧ ∀ j, x i < x j → x j < z → y < x j := by
  by_cases h : (between x z i).Nonempty
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ x h
    obtain ⟨hij, hjz⟩ : x i < x j ∧ x j < z := (Finset.mem_filter.mp hj).2
    have he : between x z j = (between x z i).erase j := by
      ext k
      simp only [between, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hjk, hkz⟩
        exact ⟨fun h => hjk.ne' (congrArg x h), hij.trans hjk, hkz⟩
      · rintro ⟨hkj, hik, hkz⟩
        have hkm := hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hkz⟩)
        exact ⟨lt_of_le_of_ne hkm (fun h => hkj (hx h.symm)), hkz⟩
    have hc : (between x z i).card = (between x z j).card + 1 := by
      rw [he, Finset.card_erase_add_one hj]
    let u := (-1 : ℝ) ^ (between x z j).card
    have hneg : u * f (x i) < 0 := by
      have h' := hs i hi
      rw [hc, pow_succ, mul_neg_one, neg_mul] at h'
      exact neg_pos.mp h'
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo hij.le
      (continuous_const.mul hf).continuousOn (show 0 ∈ Ioo (u * f (x i)) (u * f (x j))
        from ⟨hneg, hs j hjz⟩)
    refine ⟨y, hy.1, hy.2.trans hjz, (mul_eq_zero.mp hfy).resolve_left ?_, ?_⟩
    · exact pow_ne_zero _ (by norm_num)
    · exact fun k hik hkz => hy.2.trans_le
        (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hkz⟩))
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hp : 0 < f (x i) := by simpa [he] using hs i hi
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' hi.le hf.continuousOn
      (show 0 ∈ Ioo (f z) (f (x i)) from ⟨hz, hp⟩)
    exact ⟨y, hy.1, hy.2, hfy, fun k hik hkz => (h ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hik, hkz⟩⟩).elim⟩

def count (x : Fin N → ℝ) (t v : ℝ) (i : Fin N) : ℕ :=
  if x i < t then (Finset.univ.filter fun j => x i < x j ∧ x j < t).card
  else (Finset.univ.filter fun j => v < x j ∧ x j < x i).card

-- A negative value in the gap would now give N ordered roots,
-- contradicting the Haar assumption.
lemma nonneg (hh : Haar N) {x : Fin N → ℝ} {t v z : ℝ}
    (hx : StrictMono x) (he : ∀ i, x i < t ∨ v < x i) (ht : t ≤ z) (hv : z ≤ v)
    (r : Fin N → ℝ) (hr : ∀ i, 0 < (-1 : ℝ) ^ count x t v i * ev N r (x i)) :
    0 ≤ ev N r z := by
  by_contra! hz
  let f := ev N r
  have hf : Continuous f := by unfold f ev; fun_prop
  have hl (i : Fin N) : x i < z ↔ x i < t := by
    rcases he i with hi | hi
    · exact iff_of_true (hi.trans_le ht) hi
    · exact iff_of_false (hv.trans_lt hi).not_gt ((ht.trans hv).trans_lt hi).not_gt
  have hu (i : Fin N) : z < x i ↔ v < x i := by
    rcases he i with hi | hi
    · exact iff_of_false (hi.trans_le ht).not_gt (hi.trans_le (ht.trans hv)).not_gt
    · exact iff_of_true (hv.trans_lt hi) hi
  have hs (i) (hi : x i < z) : 0 < (-1 : ℝ) ^ (between x z i).card * f (x i) := by
    have h := hr i
    unfold count at h
    simp only [(hl i).mp hi, ↓reduceIte] at h
    simpa only [between, hl, f] using h
  let a := fun i => -x i
  have ha : Function.Injective a := fun i j h => hx.injective (neg_injective h)
  have hs' (i) (hi : a i < -z) :
      0 < (-1 : ℝ) ^ (between a (-z) i).card * f (-a i) := by
    have hi' : z < x i := neg_lt_neg_iff.mp hi
    have h := hr i
    unfold count at h
    simp only [(ht.trans_lt hi').not_gt, ↓reduceIte] at h
    simpa only [between, a, neg_neg, neg_lt_neg_iff, hu, f, and_comm] using h
  have hroot (i : Fin N) : ∃ y, f y = 0 ∧
      ((x i < y ∧ y < z ∧ ∀ j, x i < x j → x j < z → y < x j) ∨
       (z < y ∧ y < x i ∧ ∀ j, z < x j → x j < x i → x j < y)) := by
    rcases he i with hi | hi
    · obtain ⟨y, hy⟩ := left_root hx.injective hf hz hs i ((hl i).mpr hi)
      exact ⟨y, hy.2.2.1, Or.inl ⟨hy.1, hy.2.1, hy.2.2.2⟩⟩
    · have hneg : f (- -z) < 0 := by simpa only [neg_neg] using hz
      obtain ⟨y, hiy, hyz, hfy, hsep⟩ := left_root ha (hf.comp continuous_neg)
        (z := -z) hneg hs' i (neg_lt_neg ((hu i).mpr hi))
      refine ⟨-y, hfy, Or.inr ⟨?_, ?_, ?_⟩⟩
      · simpa only [neg_neg] using neg_lt_neg hyz
      · simpa only [a, neg_neg] using neg_lt_neg hiy
      · intro j hzj hji
        simpa only [a, neg_neg] using neg_lt_neg (hsep j (neg_lt_neg hji) (neg_lt_neg hzj))
  choose y hy hsep using hroot
  have hmono : StrictMono y := by
    intro i j hij
    have h := hx hij
    rcases hsep i with ⟨_, hi, hsi⟩ | ⟨hi, hi', _⟩ <;>
      rcases hsep j with ⟨hj, hj', _⟩ | ⟨hj, _, hsj⟩
    · exact (hsi j h (hj.trans hj')).trans hj
    · exact hi.trans hj
    · exact ((hi.trans hi').not_gt ((h.trans hj).trans hj')).elim
    · exact hi'.trans (hsj i (hi.trans hi') h)
  have hzero := hh y hmono r hy
  rw [hzero] at hz
  simp [ev] at hz

-- Interpolating strictly positive magnitudes with alternating signs lets us
-- apply the root bound to both the sum and the difference with q.
lemma regularized (hh : Haar N) (hd : NoDip N) {x w : Fin N → ℝ} {t b v D : ℝ}
    (hx : StrictMono x) (ht : t < b) (hv : b < v)
    (he : ∀ i, x i < t ∨ v < x i)
    (hw : ∀ r : Fin N → ℝ, D * ev N r b = ∑ i, w i * ev N r (x i))
    (q : Fin N → ℝ) (ε : ℝ) (heps : 0 < ε) :
    |D| * min |ev N q t| |ev N q v| ≤ ∑ i, |w i| * (|ev N q (x i)| + ε) := by
  let σ := fun i => (-1 : ℝ) ^ count x t v i
  have habs (i) : |σ i| = 1 := abs_neg_one_pow _
  obtain ⟨r, hr⟩ := surj hh x hx (fun i => σ i * (|ev N q (x i)| + ε))
  have hsign (i) : σ i * ev N r (x i) = |ev N q (x i)| + ε := by
    rw [hr, ← mul_assoc, ← sq, ← sq_abs, habs, one_pow, one_mul]
  have hq (i) : |σ i * ev N q (x i)| = |ev N q (x i)| := by
    rw [abs_mul, habs, one_mul]
  have hdom (z) (hz : t ≤ z) (hz' : z ≤ v) : |ev N q z| ≤ ev N r z := by
    apply abs_le.mpr
    constructor
    · have h := nonneg hh hx he hz hz' (r + q) (by
        intro i
        change 0 < σ i * _
        rw [add, mul_add, hsign, ← hq]
        linarith [neg_le_abs (σ i * ev N q (x i))])
      rw [add] at h
      linarith
    · have h := nonneg hh hx he hz hz' (r - q) (by
        intro i
        change 0 < σ i * _
        rw [sub, mul_sub, hsign, ← hq]
        linarith [le_abs_self (σ i * ev N q (x i))])
      rw [sub] at h
      linarith
  have hdip : min (ev N r t) (ev N r v) ≤ ev N r b := by
    refine hd x r t b v hx ht hv he fun i => ?_
    change 0 < σ i * _
    rw [hsign]
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) heps
  have htv := (ht.trans hv).le
  calc
    _ ≤ |D| * |ev N r b| := mul_le_mul_of_nonneg_left
      (((min_le_min (hdom t le_rfl htv) (hdom v htv le_rfl)).trans hdip).trans
        (le_abs_self _)) (abs_nonneg D)
    _ = |∑ i, w i * ev N r (x i)| := by rw [← abs_mul, hw]
    _ ≤ ∑ i, |w i * ev N r (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, hr, abs_mul, habs, one_mul,
        abs_of_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) heps)]

end Interp

theorem interpolation {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) (hh : Haar N) (hd : NoDip N)
    {x w : Fin m → ℝ} {t b v D : ℝ} (hx : StrictMono x) (ht : t < b) (hv : b < v)
    (he : ∀ i, x i < t ∨ v < x i) (hD : D ≠ 0)
    (hw : ∀ r : Fin N → ℝ, D * ev N r b = ∑ i, w i * ev N r (x i)) (q : Fin N → ℝ) :
    |D| * min |ev N q t| |ev N q v| ≤ ∑ i, |w i| * |ev N q (x i)| := by
  have hb (i : Fin m) : x i ≠ b := by
    rcases he i with hi | hi
    · exact (hi.trans ht).ne
    · exact (hv.trans hi).ne'
  obtain rfl := Interp.full hm hh hx hb hD hw
  have hlim : Tendsto (fun ε : ℝ => ∑ i, |w i| * (|ev m q (x i)| + ε)) (𝓝[>] 0)
      (𝓝 (∑ i, |w i| * |ev m q (x i)|)) := by
    have hc : Continuous (fun ε : ℝ => ∑ i, |w i| * (|ev m q (x i)| + ε)) := by
      fun_prop
    simpa only [add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact ge_of_tendsto hlim (Eventually.mono self_mem_nhdsWithin
    (Interp.regularized hh hd hx ht hv he hw q))
end HeatBoundary.Mesh
