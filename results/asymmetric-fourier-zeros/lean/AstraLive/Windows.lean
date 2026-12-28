import AstraLive.Geometry
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier


lemma windows {L Ω : Set ℝ} {S h : ℝ → ℝ} {C D α β H : ℝ}
    (hs : StrictMonoOn S (Ici 0)) (hi : ∀ x : ℝ, 0 ≤ x → 0 ≤ h x ∧ S (h x) = x)
    (hg : Fast S h) (ha : 1/2 < α) (hb : 0 < β) (hc : 0 < C) (hd : 0 < D)
    (hl : Spread h L α C) (ho : Spread S Ω β D)
    (_hH : 0 < H) (hup : ∀ x : ℝ, 0 ≤ x → h x ≤ H * max 1 x) :
    ∃ δ τ K R₀ : ℝ, 1 < δ ∧ (0 < τ ∧ τ < 1) ∧ 1 ≤ K ∧
      ∀ a ∈ L, R₀ ≤ rad a → Nonempty (Window L Ω a δ τ K) := by
  have ha' : 0 < α := by linarith
  obtain ⟨c,hc1,hc2⟩ := exists_between
    (show (1:ℝ)/(2*α) < 1 from (div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hc0 : 0 < c := lt_trans (by positivity) hc1
  obtain ⟨d,hcd,hd1⟩ := exists_between hc2
  obtain ⟨A,τ,hA,ht,ht',hfast⟩ := hg d (hc0.trans hcd) hd1
  let B := max 1 (max D (2*A) / β)
  have hB : 1 ≤ B := le_max_left _ _
  have hb' : 0 < B := zero_lt_one.trans_le hB
  let J := max 1 (4*H)
  have hJ : 1 ≤ J := le_max_left _ _
  let K := max (max J B) ((J+2)*B+1)
  have hjk : J ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hbk : B ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hh := inverse_top hs hi
  obtain ⟨X,hX⟩ := eventually_atTop.1 (hfast.and
    ((hh.eventually (eventually_ge_atTop C)).and
      (hh.eventually (eventually_ge_atTop (2 / (d-c))))))
  refine ⟨2*c*α,τ,K,X,(by linarith [(div_lt_iff₀ (by positivity)).mp hc1]),
    ⟨ht,ht'⟩,hJ.trans hjk,?_⟩
  intro a hla hax
  let R := rad a
  let Y := h (2*R)
  let T := 2*c*Y
  let w := (B * R^τ)⁻¹
  have hr : 1 ≤ R := rad_one _
  have hr0 : 0 < R := rad_pos _
  have hr2 : 0 < 2*R := by positivity
  obtain ⟨hfy, hyc, hyd⟩ := hX (2*R) (hax.trans (by change R ≤ 2*R; linarith))
  have hy : 0 < Y := hc.trans_le hyc
  have ht0 : 0 < T := by unfold T; positivity
  have hup' := hup _ hr2.le
  rw [max_eq_right (by linarith : 1 ≤ 2*R)] at hup'
  have htmax : T ≤ J * R := by
    calc T ≤ 2 * 1 * (H*(2*R)) := by
          unfold T
          exact mul_le_mul (by linarith) hup' hy.le (by norm_num)
         _ = 4*H * R := by ring
         _ ≤ J * R := mul_le_mul_of_nonneg_right (le_max_right _ _) hr0.le
  have hw0 : 0 < w := by unfold w; positivity
  have hpow : 1 ≤ R ^ τ := Real.one_le_rpow hr ht.le
  have hw : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hB hpow)
  have hwinv : w⁻¹ = B * R^τ := inv_inv _
  have margin : T/2+1+1 ≤ d*Y := by
    have hdy : 2 ≤ Y*(d-c) := (div_le_iff₀ (sub_pos.mpr hcd)).mp hyd
    unfold T
    linarith
  have hbo : max D (S (T/2+1+1)) * w ≤ β := by
    have hbd : max D (2*A) ≤ β * B := by
      rw [mul_comm β B]
      exact (div_le_iff₀ hb).mp (le_max_right 1 (max D (2*A) / β))
    have hd0 := hc0.trans hcd
    have hm : S (T/2+1+1) ≤ S (d*Y) :=
      hs.monotoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) margin
    rw [show w = (B * R ^ τ)⁻¹ from rfl, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← mul_assoc]
    refine max_le ?_ ?_
    · exact ((le_max_left _ _).trans hbd).trans (le_mul_of_one_le_right (by positivity) hpow)
    · change S (d*Y) ≤ A * (2*R)^τ at hfy
      refine (hm.trans hfy).trans ?_
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr0.le, ← mul_assoc]
      have h2 : (2:ℝ)^τ ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht'.le).trans_eq
        (Real.rpow_one _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans ?_ ((le_max_right _ _).trans hbd)
      nlinarith
  have hclose (x) (hx : x ∈ Ω) (y) (hy : y ∈ Ω) (hby : |y| ≤ T/2 + 1) (hne : x ≠ y) :
      w ≤ |x-y| := ho.localGap hs.monotoneOn hw hd hbo x hx y hy hby hne
  obtain ⟨E,he⟩ := hl.clip (inverse_mono hs hi) ha' hc hr2.le
  obtain ⟨B₀,hb₀,hsize⟩ := packed {y | y ∈ Ω ∧ |y| ≤ T/2+1}
    (by positivity) hw0 (fun _ h => h.2) (fun _ hx _ hy => hclose _ hx.1 _ hy.1 hy.2)
  refine ⟨⟨T,w,E,B₀,ht0,htmax.trans (mul_le_mul_of_nonneg_right hjk hr0.le),
    hw0,hw,hwinv.le.trans (mul_le_mul_of_nonneg_right hbk (by positivity)),
    (he a).mpr ⟨hla,?_⟩,fun x hx hx' => (he x).mpr ⟨hx,hx'⟩,?_,?_,
    fun y hy => ((hb₀ y).mp hy).2,?_,?_⟩⟩
  · unfold R rad
    linarith [abs_nonneg a]
  · intro x hx y hy hne
    obtain ⟨hxL,hxr⟩ := (he x).mp hx
    obtain ⟨hyL,hyr⟩ := (he y).mp hy
    have h := hl.bound (inverse_mono hs hi) hxL hyL hxr hyr hne
    rw [max_eq_right hyc] at h
    unfold T
    rw [mul_assoc (2*c) Y]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact hsize.trans ((size_bound hJ hB hr htmax hw0 ht' hwinv.le).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  · exact fun x hx hn => le_of_not_gt fun h => hn ((hb₀ x).mpr ⟨hx,h.le⟩)
  exact fun x hx y hy => hclose x hx y ((hb₀ y).mp hy).1 ((hb₀ y).mp hy).2

end AsymmetricFourier
