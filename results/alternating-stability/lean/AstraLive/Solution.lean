import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

theorem AlternatingProjectionGap.interior_counterexample :
    let H := EuclideanSpace ℝ (Fin 3)
    let A : Set H := {x | ∀ t : ℝ, 2 * t * x 1 ≤ x 0 + t ^ 2 * x 2}
    let B : Set H := {x | x 2 ≤ 1}
    let E := A ∩ B
    let appr : Set H → (ℕ → Set H) → Prop := fun S T =>
      (∀ n, (T n).Nonempty ∧ IsClosed (T n) ∧ Convex ℝ (T n)) ∧
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        (∀ x ∈ S, ‖x‖ ≤ R → ∃ y ∈ T n, dist x y < ε) ∧
        (∀ x ∈ T n, ‖x‖ ≤ R → ∃ y ∈ S, dist x y < ε)
    let proj : Set H → H → H → Prop := fun S x p =>
      p ∈ S ∧ ∀ y ∈ S, inner ℝ (x - p) (y - p) ≤ 0
    IsClosed A ∧ Convex ℝ A ∧ IsClosed B ∧ Convex ℝ B ∧
    (∃ c : H, Metric.closedBall c (1 / 4) ⊆ E) ∧
    (∀ R : ℝ, ∃ x ∈ E, R < ‖x‖) ∧
    (∀ δ : ℝ, 0 < δ → ∃ x ∈ B, (∃ y ∈ A, dist x y < δ) ∧
      ∀ z ∈ E, 1 / 2 ≤ dist x z) ∧
    (∀ U V : ℕ → Set H, appr A U → appr B V →
      ∀ a b : ℕ → H, (∀ n, proj (V n) (a n) (b n) ∧ proj (U n) (b n) (a (n + 1))) →
      ∃ p ∈ E, Filter.Tendsto a Filter.atTop (nhds p) ∧
        Filter.Tendsto b Filter.atTop (nhds p)) := by
  intro H A B E appr proj
  let vec : ℝ → ℝ → ℝ → H := fun a b d => WithLp.toLp 2 ![a,b,d]
  have coord (x y : H) (i : Fin 3) : |x i - y i| ≤ dist x y := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (x - y) i
  have cont (i : Fin 3) : Continuous (fun x : H => x i) := by
    apply Metric.continuous_iff.mpr
    intro x ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    rw [Real.dist_eq]
    exact (coord y x i).trans_lt hy
  have cla : IsClosed A := by
    have eq : A = ⋂ t : ℝ, {x : H | 2 * t * x 1 ≤ x 0 + t ^ 2 * x 2} := by
      ext x
      rw [Set.mem_iInter]
      rfl
    rw [eq]
    apply isClosed_iInter
    intro t
    exact isClosed_le (continuous_const.mul (cont 1))
      ((cont 0).add (continuous_const.mul (cont 2)))
  have cva : Convex ℝ A := by
    intro x hx y hy r s hr hs _
    intro t
    change 2 * t * (r * x 1 + s * y 1) ≤ r * x 0 + s * y 0 +
      t ^ 2 * (r * x 2 + s * y 2)
    linarith only [mul_le_mul_of_nonneg_left (hx t) hr,
      mul_le_mul_of_nonneg_left (hy t) hs]
  have clb : IsClosed B := isClosed_le (cont 2) continuous_const
  have cvb : Convex ℝ B := by
    intro x hx y hy r s hr hs hrs
    change x 2 ≤ 1 at hx
    change y 2 ≤ 1 at hy
    change r * x 2 + s * y 2 ≤ 1
    linarith only [mul_le_mul_of_nonneg_left hx hr,
      mul_le_mul_of_nonneg_left hy hs, hrs]
  let c := vec 1 0 (1/2)
  have ball : Metric.closedBall c (1/4) ⊆ E := by
    intro z hz
    have h (i : Fin 3) := abs_le.mp ((coord z c i).trans (Metric.mem_closedBall.mp hz))
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    change -(1/4 : ℝ) ≤ z 0 - 1 ∧ z 0 - 1 ≤ 1/4 at h0
    change -(1/4 : ℝ) ≤ z 1 - 0 ∧ z 1 - 0 ≤ 1/4 at h1
    change -(1/4 : ℝ) ≤ z 2 - 1/2 ∧ z 2 - 1/2 ≤ 1/4 at h2
    refine ⟨?_, show z 2 ≤ 1 by linarith only [h2.2]⟩
    intro t
    have hh := mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h1.2)
    have hzz := mul_le_mul_of_nonneg_left h2.1 (sq_nonneg t)
    linarith only [h0.1, hh, hzz, sq_nonneg (t - 4 * z 1)]
  refine ⟨cla, cva, clb, cvb, ⟨c, ball⟩, ?_, ?_, ?_⟩
  · intro R
    let z := vec (|R|+1) 0 0
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · intro t
      change 2*t*0 ≤ |R|+1+t^2*0
      linarith only [abs_nonneg R]
    · exact show (0 : ℝ) ≤ 1 from zero_le_one
    · have h := PiLp.norm_apply_le z 0
      change ‖(|R|+1 : ℝ)‖ ≤ ‖z‖ at h
      rw [Real.norm_eq_abs] at h
      linarith only [le_abs_self R, le_abs_self (|R|+1), h]
  · intro δ hδ
    let u := min (δ/4) (1/2)
    have hu : 0 < u := lt_min (by linarith only [hδ]) (by norm_num)
    have hud : u ≤ δ/4 := min_le_left _ _
    have hub : u ≤ 1/2 := min_le_right _ _
    let n := 1/u
    have hnu : n*u = 1 := div_mul_cancel₀ 1 hu.ne'
    have hn : 0 < n := one_div_pos.mpr hu
    have hn1 : 1 ≤ n := by
      linarith only [hnu, hn, mul_le_mul_of_nonneg_left hub hn.le]
    let x := vec (n^2) (n+1) 1
    let y := vec (n^2) (n+1) ((1+u)^2)
    refine ⟨x, show (1 : ℝ) ≤ 1 from le_rfl, ⟨y, ?_, ?_⟩, ?_⟩
    · intro t
      change 2*t*(n+1) ≤ n^2 + t^2*(1+u)^2
      linarith only [sq_nonneg (n - t*(1+u)), congrArg (fun r : ℝ => t*r) hnu]
    · rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      change Real.sqrt (‖(n^2-n^2 : ℝ)‖^2 + ‖(n+1-(n+1) : ℝ)‖^2 +
        ‖(1-(1+u)^2 : ℝ)‖^2) < δ
      rw [sub_self, sub_self, norm_zero, show (0 : ℝ)^2 = 0 by norm_num,
        zero_add, zero_add, Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
      apply abs_lt.mpr
      constructor <;> linarith only [mul_le_mul_of_nonneg_left hub hu.le,
        hu, hud, sq_nonneg u]
    · intro z hz
      apply le_of_not_gt
      intro h
      have h0 := (abs_lt.mp ((coord x z 0).trans_lt h)).1
      have h1 := (abs_lt.mp ((coord x z 1).trans_lt h)).2
      change -(1/2 : ℝ) < n^2 - z 0 at h0
      change n+1-z 1 < 1/2 at h1
      have hz2 : z 2 ≤ 1 := hz.2
      linarith only [hz.1 n, h0, hn1, mul_lt_mul_of_pos_left h1 hn,
        mul_le_mul_of_nonneg_left hz2 (sq_nonneg n)]
  · intro U V hU hV a b hproj
    have late (S : Set H) (W : ℕ → Set H) (hball : Metric.closedBall c (1/4) ⊆ S)
        (hW : appr S W) : ∃ N : ℕ, ∀ n ≥ N, ∀ x p : H, proj (W n) x p →
        dist x p / 4 ≤ ‖x - c‖ ^ 2 - ‖p - c‖ ^ 2 := by
      obtain ⟨N, hN⟩ := hW.2 (‖c‖+1) (by linarith [norm_nonneg c]) (1/8) (by norm_num)
      refine ⟨N, ?_⟩
      intro n hn x p hp
      let s := x - p
      have loss : ‖s‖/8 ≤ inner ℝ s (p - c) := by
        by_cases hs : s = 0
        · simp [hs]
        have hnz : 0 < ‖s‖ := norm_pos_iff.mpr hs
        let u : H := ((1/4)/‖s‖) • s
        have hu : ‖u‖ = 1/4 := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hnz.ne']
        have hi : inner ℝ s u = ‖s‖/4 := by
          dsimp only [u]
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
          <;> ring
        have huc : u+c ∈ Metric.closedBall c (1/4) := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, hu]
        have hnorm : ‖u+c‖ ≤ ‖c‖ + 1 := by linarith only [norm_add_le u c, hu]
        obtain ⟨z, hz, hd⟩ := (hN n hn).1 (u+c) (hball huc) hnorm
        rw [dist_eq_norm] at hd
        have hcomp := (real_inner_le_norm s (u+c-z)).trans
          (mul_le_mul_of_nonneg_left hd.le hnz.le)
        have hv : inner ℝ s (z-p) ≤ 0 := hp.2 z hz
        rw [inner_sub_right, inner_add_right] at hcomp
        rw [inner_sub_right] at hv ⊢
        linarith only [hi, hcomp, hv]
      have eq : x-c = s+(p-c) := (sub_add_sub_cancel x p c).symm
      rw [dist_eq_norm, eq, norm_add_sq_real]
      change ‖s‖ / 4 ≤ _
      linarith only [sq_nonneg ‖s‖, loss]
    obtain ⟨NU, hNU⟩ := late A U (fun _ hz => (ball hz).1) hU
    obtain ⟨NV, hNV⟩ := late B V (fun _ hz => (ball hz).2) hV
    let N := max NU NV
    let D : ℕ → ℝ := fun n => ‖a n - c‖ ^ 2
    have step (n : ℕ) (hn : N ≤ n) :
        dist (a n) (b n) + dist (b n) (a (n+1)) ≤ 4 * (D n - D (n+1)) := by
      have ha := hNU n ((le_max_left _ _).trans hn) _ _ (hproj n).2
      have hb := hNV n ((le_max_right _ _).trans hn) _ _ (hproj n).1
      dsimp only [D]
      linarith only [ha, hb]
    have span (n : ℕ) (hn : N ≤ n) (m : ℕ) (hm : n ≤ m) :
        dist (a n) (a m) ≤ 4*(D n - D m) := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        linarith only [dist_triangle (a n) (a m) (a (m+1)),
          dist_triangle (a m) (b m) (a (m+1)), ih, step m (hn.trans hm)]
    have near (ε : ℝ) (hε : 0 < ε) :
        ∃ t : ℕ, ∀ n ≥ t, dist (a t) (a n) < ε ∧ dist (a t) (b n) < ε := by
      let F : Set ℝ := {r | ∃ i ≥ N, D i = r}
      have nonempty : F.Nonempty := ⟨D N, N, le_rfl, rfl⟩
      have below : BddBelow F := by
        refine ⟨0, ?_⟩
        rintro r ⟨i, _, rfl⟩
        exact sq_nonneg _
      obtain ⟨r, hr, hs⟩ := exists_lt_of_csInf_lt nonempty
        (show sInf F < sInf F + ε/4 by linarith only [hε])
      obtain ⟨t, ht, rfl⟩ := hr
      have low (i : ℕ) (hi : N ≤ i) : sInf F ≤ D i :=
        csInf_le below ⟨i, hi, rfl⟩
      refine ⟨t, ?_⟩
      intro n hn
      have kn := ht.trans hn
      have mid := span t ht n hn
      constructor
      · linarith only [low n kn, mid, hs]
      · linarith only [low (n+1) (Nat.le_succ_of_le kn), mid, hs,
          dist_triangle (a t) (a n) (b n), step n kn, dist_nonneg (x := b n) (y := a (n+1))]
    have cau : CauchySeq a := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨t, ht⟩ := near (ε/2) (half_pos hε)
      refine ⟨t, ?_⟩
      intro m hm n hn
      linarith only [dist_triangle (a m) (a t) (a n), dist_comm (a m) (a t),
        (ht m hm).1, (ht n hn).1]
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete cau
    have hb : Filter.Tendsto b Filter.atTop (nhds p) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨t, ht⟩ := near (ε/3) (by linarith only [hε])
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hp (ε/3) (by linarith only [hε])
      refine ⟨max t k, ?_⟩
      intro n hn
      have htn := ht n ((le_max_left _ _).trans hn)
      have hkn := hk n ((le_max_right _ _).trans hn)
      linarith only [dist_triangle (b n) (a t) p, dist_comm (b n) (a t),
        dist_triangle (a t) (a n) p, htn.1, htn.2, hkn]
    have mem (S : Set H) (W : ℕ → Set H) (hs : IsClosed S) (hw : appr S W)
        (v : ℕ → H) (hv : Filter.Tendsto v Filter.atTop (nhds p))
        (hm : ∀ n, v n ∈ W n) : p ∈ S := by
      rw [← hs.closure_eq]
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      have he : 0 < ε/2 := half_pos hε
      obtain ⟨j, hj⟩ := hw.2 (‖p‖+ε) (by linarith [norm_nonneg p]) (ε/2) he
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hv (ε/2) he
      let i := max j k
      have hki : dist (v i) p < ε/2 := hk i (le_max_right _ _)
      have norm : ‖v i‖ ≤ ‖p‖ + ε := by
        have h := norm_sub_norm_le (v i) p
        rw [dist_eq_norm] at hki
        linarith only [h, hki, hε]
      obtain ⟨z, hz, hd⟩ := (hj i (le_max_left _ _)).2 (v i) (hm i) norm
      exact ⟨z, hz, by linarith only [dist_triangle p (v i) z, dist_comm p (v i), hki, hd]⟩
    have hs : Filter.Tendsto (fun n => a (n+1)) Filter.atTop (nhds p) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hp ε hε
      exact ⟨k, fun n hn => hk (n+1) (Nat.le_succ_of_le hn)⟩
    exact ⟨p, ⟨mem A U cla hU _ hs (fun n => (hproj n).2.1),
      mem B V clb hV b hb (fun n => (hproj n).1.1)⟩, hp, hb⟩
