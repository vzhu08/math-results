import AstraLive.GrowthFocused
import AstraLive.GrowthChoose
import AstraLive.GrowthPatch

namespace NonnegativeControl
open Set

lemma controlled.weaken {S : Finset ℂ} {n : ℕ} {W R η d C R' η' C' : ℝ} {u : ℂ}
    (h : controlled S n W R η d C u) (hr : R ≤ R') (he : η' ≤ η) (hc : C ≤ C') :
    controlled S n W R' η' d C' u := by
  intro P hP f hf ha hn a b hab hp foc D hD
  refine le_trans (h P hP f hf ha hn a b hab hp ?_ D hD) (add_le_add_right hc _)
  refine ⟨foc.mem,foc.lo,foc.hi,fun z hz x hx v hv => hr.trans (foc.away z hz x hx v hv),
    foc.active,?_⟩
  intro z hz hlt t ht
  exact (foc.small z hz hlt t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (add_nonneg (sub_nonneg.mpr foc.hi) (tail_pos _ _ _ _).le))
    (foc.active t ht).le)

lemma uniform_modes (S : Finset ℂ) (n : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (U : Finset ℂ) (hU : ∀ u ∈ U, u ∈ S ∧ 0 ≤ u.im) :
    ∃ R η : ℝ, 0 < R ∧ 0 < η ∧
      ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ U, controlled S n W R η d C u := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1,1,one_pos,one_pos,fun _ _ => ⟨0,le_rfl,by simp⟩⟩
  | @insert u U _ ih =>
    obtain ⟨hu,h₀⟩ := hU u (Finset.mem_insert_self _ _)
    obtain ⟨R,η,hr,he,h⟩ := one_mode S n hW u hu h₀
    obtain ⟨R',η',hr',he',h'⟩ := ih fun z hz => hU z (Finset.mem_insert_of_mem hz)
    refine ⟨max R R',min η η',hr.trans_le (le_max_left _ _),lt_min he he',?_⟩
    intro d hd
    obtain ⟨C,hc,hc'⟩ := h d hd
    obtain ⟨B,hb,hb'⟩ := h' d hd
    refine ⟨max C B,hc.trans (le_max_left _ _),?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hc'.weaken (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
    · exact (hb' _ hz).weaken (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)

theorem growth_all (S : Finset ℂ) (n : ℕ) {W : ℝ} (hW : 0 ≤ W)
    (hwidth : ∀ w ∈ S, w.im = 0 → ∀ z ∈ S, w.re = z.re → 0 ≤ z.im → z.im ≤ W)
    (g G : ℝ) (hg : 0 ≤ g) (hG : 0 ≤ G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℂ → Polynomial ℂ, (∀ z ∈ S, (P z).natDegree ≤ n) →
    ∀ f : ℝ → ℝ, (∀ t : ℝ, (f t : ℂ) = ∑ z ∈ S, Complex.exp (z*t) * (P z).eval (t:ℂ)) →
    AnalyticOnNhd ℝ f univ → (∃ t, f t ≠ 0) →
    ∀ T : ℝ, 0 < T → (∀ t ∈ Icc 0 T, 0 ≤ f t) →
    (∀ a b, 0 ≤ a → a < b → b ≤ T → ∀ D : Finset ℝ,
      (∀ t ∈ D, t ∈ Icc a b ∧ f t = 0) → 2*Real.pi*(D.card:ℝ) ≤ G + g*(b-a)) →
    ∀ D : Finset ℝ, (∀ t ∈ D, t ∈ Icc 0 T ∧ f t = 0) →
      2*Real.pi*(D.card:ℝ) ≤ W*T + C := by
  classical
  obtain ⟨R,η,hR,hη,hm⟩ := uniform_modes S n hW (S.filter (fun z => 0 ≤ z.im))
    (fun _ h => Finset.mem_filter.mp h)
  obtain ⟨N,H,d,hH,hd,hf⟩ := focus_mode S n hR hη hwidth
  obtain ⟨C,hC,hc⟩ := hm d hd
  let B := C + 2*Real.pi + G + g * (2*(H+1))
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨(2*((N:ℝ)+1)+1)*B,by positivity,?_⟩
  intro P hP f he ha hn T ht hp hrough D hD
  obtain ⟨F,hF,hf'⟩ := hf P hP
  have hpart : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      (b-a ≤ 2*(H+1) ∨ ∀ x ∈ insert T F, x < a-H ∨ b+H < x) →
      ∀ E : Finset ℝ, (∀ t ∈ E, t ∈ Icc a b ∧ f t = 0) →
        2*Real.pi*(E.card:ℝ) ≤ W*(b-a) + B := by
    intro a b h₀ hab hb hbad E hE
    have hw := mul_nonneg hW (sub_nonneg.mpr hab)
    have hlim : C + 2*Real.pi + G ≤ B := le_add_of_nonneg_right (by positivity)
    rcases hab.eq_or_lt with eq|hlt
    · have hs : E ⊆ {a} := by
        intro x hx
        rw [Finset.mem_singleton]
        exact le_antisymm ((hE x hx).1.2.trans eq.ge) (hE x hx).1.1
      have hh : (E.card:ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hs).trans (by simp)
      nlinarith [Real.pi_pos]
    rcases hbad with hshort|hgood
    · have hh := hrough a b h₀ hlt hb E hE
      unfold B
      linarith [mul_le_mul_of_nonneg_left hshort hg,Real.pi_pos]
    have hT : b+H < T := (hgood T (Finset.mem_insert_self _ _)).resolve_left (by linarith)
    obtain ⟨u,hu⟩ := hf' f he hn a b hab (fun t ht' =>
      hp t ⟨h₀.trans ht'.1,ht'.2.trans hT.le⟩) (fun x hx => hgood x (Finset.mem_insert_of_mem hx))
    have hi := hc u (Finset.mem_filter.mpr ⟨hu.mem,hu.lo⟩) P hP f he ha hn a b hlt
      (fun t ht' => hp t ⟨h₀.trans ht'.1,ht'.2.trans hb⟩) hu E hE
    linarith [Real.pi_pos]
  have hres := patch_count _ hH hB f hpart 0 T le_rfl ht.le le_rfl D hD
  rw [sub_zero] at hres
  have hle : ((insert T F).card : ℝ) ≤ (N:ℝ)+1 := by
    exact_mod_cast (Finset.card_insert_le T F).trans (Nat.add_le_add_right hF 1)
  exact hres.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) hB) _)

end NonnegativeControl
