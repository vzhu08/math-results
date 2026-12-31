import AstraLive.Basic

namespace Sharp
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable (F : X → Set Y) (x₀ : X) (y₀ : Y)

private def holeAt (α d : ℝ) : Prop :=
  ∀ (x : X) (b : Y), dist x x₀ < d → dist b y₀ < d →
    ∀ y ∈ F x, ∀ R : ℝ, 0 < R → dist b y < α * R →
      ∃ z : X, dist z x < R ∧ b ∈ F z

-- Lifting from the base point bounds the radius of every sufficiently local failure.
private theorem holeFailure (h₀ : y₀ ∈ F x₀) {α β d e : ℝ}
    (ha : 0 < α) (hb : 0 < β) (he : 0 < e) (hed : e ≤ d)
    (hl : holeAt F x₀ y₀ α d) (hn : ¬ Lift F x₀ y₀ 0 β) :
    ∃ (x : X) (b y : Y) (R : ℝ),
      dist x x₀ < e / 8 ∧ dist b y₀ < e / 8 ∧ y ∈ F x ∧ 0 < R ∧ R < e / 4 ∧
      dist b y < β * R ∧ β * R < e / 4 ∧ ∀ z : X, b ∈ F z → R ≤ dist z x := by
  let r := e / (8 * (β + 1))
  have hp : 0 < 8 * (β + 1) := by linarith only [hb]
  have hr : 0 < r := div_pos he hp
  have hre : r * (8 * (β + 1)) = e := div_mul_cancel₀ _ hp.ne'
  have hrs : r < e / 8 := by linarith only [hre, mul_pos hb hr]
  have hbr : β * (2 * r) < e / 4 := by linarith only [hre, hr]
  by_contra hbad
  apply hn
  refine ⟨min r (α * r), lt_min hr (mul_pos ha hr), ?_⟩
  intro x b hx hb' y hy R hR hby
  simp only [Pi.zero_apply, add_zero] at hby
  simp only [Pi.zero_apply, sub_zero]
  by_contra hmiss
  have hm : ∀ z : X, b ∈ F z → R ≤ dist z x :=
    fun z hz => le_of_not_gt fun hz' => hmiss ⟨z, hz', hz⟩
  have hxr := (lt_min_iff.mp hx).1
  obtain ⟨hbr', hba⟩ := lt_min_iff.mp hb'
  obtain ⟨z, hz, hzb⟩ := hl x₀ b (by rw [dist_self]; exact he.trans_le hed)
    (by linarith only [hbr', hrs, he, hed]) y₀ h₀ r hr hba
  have hRr : R < 2 * r := by
    linarith only [hm z hzb, dist_triangle z x₀ x, dist_comm x₀ x, hz, hxr]
  exact hbad ⟨x, b, y, R, hxr.trans hrs, hbr'.trans hrs, hy, hR,
    by linarith only [hRr, hrs], hby, (mul_lt_mul_of_pos_left hRr hb).trans hbr, hm⟩

private theorem holeStep (b y : Y) {α L : ℝ} (h : dist b y < 8 * α * L) :
    ∃ w : Y, dist w y < α * L ∧ dist b w < α * (7 * L) := by
  let p : ℝ := 1 / 8
  have hp : 0 ≤ p := by dsimp [p]; norm_num
  have hp' : 0 ≤ 1 - p := by dsimp [p]; norm_num
  refine ⟨y + p • (b - y), ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp,
      ← dist_eq_norm]
    dsimp [p]
    linarith only [h]
  · have hw : b - y - p • (b - y) = (1 - p) • (b - y) := by
      rw [sub_smul, one_smul]
    rw [dist_eq_norm, sub_add_eq_sub_sub, hw, norm_smul, Real.norm_of_nonneg hp',
      ← dist_eq_norm]
    dsimp [p]
    linarith only [h]

-- With α = ρ - δ and β = ρ + δ the loss is exactly δ(R + 7L).
private theorem holeLengths {α β ρ ε δ R : ℝ} (ha : 0 < α) (hab : α < β)
    (hae : α = ρ - δ) (hbe : β = ρ + δ) (hδ : 0 < δ)
    (hδρ : 100 * δ ≤ ρ) (hδε : 100 * δ ≤ ε) (hR : 0 < R) :
    ∃ L D : ℝ, 0 < L ∧ 0 < D ∧ 8 * D < R ∧ D + 7 * L = R ∧
      8 * α * L = β * R ∧ α * L < (ρ + ε - 2 * δ) * D := by
  let L := β * R / (8 * α)
  let D := R - 7 * L
  have hp : 0 < 8 * α := by linarith only [ha]
  have hL : 0 < L := div_pos (mul_pos (ha.trans hab) hR) hp
  have hs : 8 * α * L = β * R := mul_div_cancel₀ _ hp.ne'
  have hsmall : 16 * β < 17 * α := by linarith only [hae, hbe, hδρ, hδ]
  have hmin : R < 8 * L := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hs, mul_lt_mul_of_pos_right hab hR]
  have hmax : 128 * L < 17 * R := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hs, mul_lt_mul_of_pos_right hsmall hR]
  have hsum : D + 7 * L = R := sub_add_cancel _ _
  have hlow : R < 16 * D := by linarith only [hsum, hmax, hR]
  have hD : 0 < D := by linarith only [hlow, hR]
  refine ⟨L, D, hL, hD, by linarith only [hsum, hmin], hsum, hs, ?_⟩
  have heq : α * L - ρ * D = δ * (R + 7 * L) := by
    rw [hae, hbe] at hs
    rw [hae]
    change (ρ - δ) * L - ρ * (R - 7 * L) = _
    linarith only [hs]
  have hwidth : R + 7 * L < 98 * D := by linarith only [hlow, hsum, hD]
  linarith only [heq, mul_lt_mul_of_pos_left hwidth hδ, mul_le_mul_of_nonneg_right hδε hD.le]

-- If x is too close to the base, lift the other end of the short segment.
private theorem holeCenter {α β d e R L D : ℝ} {x : X} {b y : Y}
    (ha : 0 < α) (he : 0 < e) (hed : e ≤ d) (hl : holeAt F x₀ y₀ α d)
    (hx : dist x x₀ < e / 8) (hb : dist b y₀ < e / 8) (hy : y ∈ F x)
    (hR : 0 < R) (hRe : R < e / 4) (hby : dist b y < β * R) (hβe : β * R < e / 4)
    (hm : ∀ z : X, b ∈ F z → R ≤ dist z x)
    (hL : 0 < L) (hD : 0 < D) (hsize : 8 * D < R) (hsum : D + 7 * L = R)
    (hs : 8 * α * L = β * R) :
    ∃ (c : X) (v w : Y), v ∈ F c ∧ dist c x₀ + D < e ∧ 2 * D ≤ dist c x₀ ∧
      dist w y₀ < e ∧ dist w v < α * L ∧ ∀ z : X, dist z c < D → w ∉ F z := by
  have hbd : dist b y₀ < d := by linarith only [hb, he, hed]
  have hxd : dist x x₀ < d := by linarith only [hx, he, hed]
  have hnear (z : X) (hz : dist z x < R) : dist z x₀ < d := by
    linarith only [dist_triangle z x x₀, hz, hRe, hx, he, hed]
  have h7 : 0 < 7 * L := by linarith only [hL]
  have hstep : dist b y < 8 * α * L := hby.trans_eq hs.symm
  by_cases hfar : R / 4 ≤ dist x x₀
  · obtain ⟨w, hwy, hbw⟩ := holeStep b y hstep
    refine ⟨x, y, w, hy, ?_, ?_, ?_, hwy, ?_⟩
    · linarith only [hx, hsize, hRe, he]
    · linarith only [hfar, hsize]
    · linarith only [dist_triangle w b y₀, dist_comm w b, hbw, hs, hβe, hb, he, mul_pos ha hL]
    · intro z hz hw
      have hzd := hnear z (by linarith only [hz, hsize, hR])
      obtain ⟨p, hp, hpb⟩ := hl z b hzd hbd w hw (7 * L) h7 hbw
      linarith only [hm p hpb, dist_triangle p z x, hz, hp, hsum]
  · have hstep' : dist y b < 8 * α * L := by rw [dist_comm]; exact hstep
    obtain ⟨v, hvb, hyv⟩ := holeStep y b hstep'
    have hvd : dist v y₀ < d := by
      linarith only [dist_triangle v b y₀, hvb, hs, hβe, hb, he, hed]
    obtain ⟨c, hc, hcv⟩ := hl x v hxd hvd y hy (7 * L) h7 (by rw [dist_comm]; exact hyv)
    have hcd := hnear c (by linarith only [hc, hsum, hD])
    have hbv : dist b v < α * L := by rw [dist_comm]; exact hvb
    obtain ⟨z, hz, hzb⟩ := hl c b hcd hbd v hcv L hL hbv
    refine ⟨c, v, b, hcv, ?_, ?_, ?_, hbv, ?_⟩
    · linarith only [dist_triangle c x x₀, hc, hx, hsum, hRe, he]
    · linarith only [hm z hzb, dist_triangle z c x, dist_triangle c x₀ x,
        dist_comm x₀ x, lt_of_not_ge hfar, hz, hsum, hsize, hR]
    · linarith only [hb, he]
    · intro p hp hpb
      linarith only [hm p hpb, dist_triangle p c x, hp, hc, hsum]

-- One direction suffices for all t, including t = ρ, since ρq < α.
private theorem holeTilt (c : X) (v w : Y) {α ρ ε δ D d e : ℝ}
    (hρ : 0 < ρ) (ha : 0 < α) (hae : α = ρ - δ) (hδ : 0 < δ)
    (hδρ : 100 * δ ≤ ρ) (hed : e ≤ d) (heε : e ≤ ε) (hl : holeAt F x₀ y₀ α d)
    (hD : 0 < D) (hv : v ∈ F c) (hc : dist c x₀ + D < e) (hsep : 2 * D ≤ dist c x₀)
    (hw : dist w y₀ < e) (hres : dist w v < (ρ + ε - 2 * δ) * D)
    (hm : ∀ z : X, dist z c < D → w ∉ F z) :
    ∃ u : Y, Hole F x₀ y₀ ρ ε c D u := by
  have hcd : dist c x₀ < d := by linarith only [hc, hD, hed]
  have hwd := hw.trans_le hed
  have hmin : α * D ≤ dist w v := by
    apply le_of_not_gt
    intro h
    obtain ⟨z, hz, hzw⟩ := hl c w hcd hwd v hv D hD h
    exact hm z hz hzw
  have hpos := (mul_pos ha hD).trans_le hmin
  let n := (dist w v)⁻¹ • (w - v)
  have hn : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le, ← dist_eq_norm,
      inv_mul_cancel₀ hpos.ne']
  have hdir : dist w v • n = w - v := smul_inv_smul₀ hpos.ne' _
  let q := (ρ - 2 * δ) / ρ
  have hq : 0 ≤ q := div_nonneg (by linarith only [hδρ, hδ]) hρ.le
  have hq1 : q ≤ 1 := (div_le_iff₀ hρ).mpr (by linarith only [hδ])
  have hqρ : q * ρ = ρ - 2 * δ := div_mul_cancel₀ _ hρ.ne'
  have hu : ‖q • n‖ = q := by rw [norm_smul, Real.norm_of_nonneg hq, hn, mul_one]
  refine ⟨q • n, hD, hsep, by linarith only [hc, hD, heε], hu.trans_le hq1,
    v, hv, w, hw.trans_le heε, ?_⟩
  intro t ht htρ
  have htq : t * q < α := by
    linarith only [mul_le_mul_of_nonneg_right htρ hq, hqρ, hae, hδ]
  constructor
  · have hgap : t - t * q ≤ 2 * δ := by
      linarith only [mul_le_mul_of_nonneg_right htρ (sub_nonneg.mpr hq1), hqρ]
    have hdiff : 0 ≤ dist w v - t * (D * q) := by
      linarith only [hmin, mul_lt_mul_of_pos_right htq hD]
    have hvec : w - (v + t • (D • (q • n))) = (dist w v - t * (D * q)) • n := by
      rw [sub_smul, hdir, mul_smul, mul_smul, sub_add_eq_sub_sub]
    rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg hdiff, hn, mul_one]
    linarith only [hres, mul_le_mul_of_nonneg_right hgap hD.le]
  · intro z hz hwz
    have hzd : dist z x₀ < d := by
      linarith only [dist_triangle z c x₀, hz, hc, hed]
    have hdepth := sub_pos.mpr hz
    have hbound : dist w (w - t • ((D - dist z c) • (q • n))) < α * (D - dist z c) := by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg ht,
        norm_smul, Real.norm_of_nonneg hdepth.le, hu]
      linarith only [mul_lt_mul_of_pos_right htq hdepth]
    obtain ⟨p, hp, hpw⟩ := hl z w hzd hwd _ hwz (D - dist z c) hdepth hbound
    exact hm p (by linarith only [dist_triangle p z c, hp]) hpw

theorem hole (h₀ : y₀ ∈ F x₀) (ρ : ℝ) (hρ : 0 < ρ) (h : Rate F x₀ y₀ 0 ρ)
    (ε : ℝ) (hε : 0 < ε) : ∃ c D u, Hole F x₀ y₀ ρ ε c D u := by
  let δ := min ρ ε / 100
  have hδ : 0 < δ := div_pos (lt_min hρ hε) (by norm_num)
  have hδρ : 100 * δ ≤ ρ := by dsimp [δ]; linarith only [min_le_left ρ ε]
  have hδε : 100 * δ ≤ ε := by dsimp [δ]; linarith only [min_le_right ρ ε]
  let α := ρ - δ
  let β := ρ + δ
  have ha : 0 < α := by dsimp [α]; linarith only [hδρ, hδ]
  have haρ : α < ρ := sub_lt_self _ hδ
  have hρb : ρ < β := lt_add_of_pos_right _ hδ
  have hab := haρ.trans hρb
  have hl' : ∃ d : ℝ, 0 < d ∧ holeAt F x₀ y₀ α d := by
    simpa only [Lift, holeAt, Pi.zero_apply, add_zero, sub_zero] using h.1 α ha haρ
  obtain ⟨d, hd, hl⟩ := hl'
  let e := min d ε
  have he : 0 < e := lt_min hd hε
  have hed : e ≤ d := min_le_left _ _
  have heε : e ≤ ε := min_le_right _ _
  obtain ⟨x, b, y, R, hx, hb, hy, hR, hRe, hby, hβe, hm⟩ :=
    holeFailure F x₀ y₀ h₀ ha (ha.trans hab) he hed hl (h.2 β hρb)
  obtain ⟨L, D, hL, hD, hsize, hsum, hs, hcost⟩ :=
    holeLengths ha hab (show α = ρ - δ from rfl) rfl hδ hδρ hδε hR
  obtain ⟨c, v, w, hv, hc, hsep, hw, hwv, hmiss⟩ :=
    holeCenter F x₀ y₀ ha he hed hl hx hb hy hR hRe hby hβe hm hL hD hsize hsum hs
  exact ⟨c, D, holeTilt F x₀ y₀ c v w hρ ha rfl hδ hδρ hed heε hl hD hv hc hsep hw
    (hwv.trans hcost) hmiss⟩

end Sharp
