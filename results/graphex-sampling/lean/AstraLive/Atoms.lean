import AstraLive.Discrete
import AstraLive.Solution

noncomputable section
open Filter Topology Finset
namespace VertexSample.Atoms

/-- Relabel without needing an enumeration of isomorphism classes. -/
theorem compress (s : Finset ℕ) :
    ∃ σ : Equiv.Perm ℕ, ∀ i ∈ s, σ i < s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hσ⟩ := ih
    rw [card_insert_of_notMem hi]
    by_cases h : σ i < s.card
    · refine ⟨σ, ?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · omega
      · exact Nat.lt_succ_of_lt (hσ j hj)
    refine ⟨σ.trans (Equiv.swap (σ i) s.card), ?_⟩
    intro j hj
    rw [Equiv.trans_apply]
    rcases mem_insert.mp hj with rfl | hj
    · simp
    · have hj' := hσ j hj
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      omega

theorem representatives (m : ℕ) (G : Graph) (hG : (verts G).card ≤ m) :
    ∃ H ∈ (range m).powerset.powerset, ∃ σ, rename σ G = H := by
  obtain ⟨σ,hσ⟩ := compress (verts G)
  refine ⟨rename σ G, mem_powerset.mpr ?_, σ, rfl⟩
  intro e he
  apply mem_powerset.mpr
  intro v hv
  have hv' := KernelAux.verts_edge he hv
  rw [KernelAux.rename_verts] at hv'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv'
  exact mem_range.mpr ((hσ _ hi).trans_le hG)

theorem compose (σ τ : Equiv.Perm ℕ) (G : Graph) :
    rename τ (rename σ G) = rename (σ.trans τ) G := by
  simp only [rename, image_image, Function.comp_def]
  rfl

theorem atom_test (H : Graph) : Test (atom H) := by
  constructor
  · intro σ G
    have h : (∃ τ, rename τ (rename σ G) = H) ↔ (∃ τ, rename τ G = H) := by
      constructor
      · rintro ⟨τ,hτ⟩
        exact ⟨σ.trans τ, (compose σ τ G).symm.trans hτ⟩
      · rintro ⟨τ,hτ⟩
        refine ⟨σ.symm.trans τ, ?_⟩
        rw [compose, show σ.trans (σ.symm.trans τ) = τ by ext; simp]
        exact hτ
    unfold atom
    by_cases he : ∃ τ, rename τ G = H
    · rw [ite_eq_left (h.mpr he), ite_eq_left he]
    · rw [ite_eq_right (mt h.mp he), ite_eq_right he]
  · intro G
    unfold atom
    split <;> simp

def away (H : Graph) (f : Obs) : Obs := fun G => f G - f H * atom H G

theorem away_cases (H G : Graph) {f : Obs} (hi : InvTest f) :
    (away H f G = 0) ∨ (away H f G = f G ∧ ¬ ∃ σ, rename σ G = H) := by
  by_cases h : ∃ σ, rename σ G = H
  · left
    have eq : f H = f G := by obtain ⟨σ,rfl⟩ := h; exact hi σ G
    simp [away,atom,h,eq]
  · exact .inr ⟨by simp [away,atom,h], h⟩

theorem split_atom {μ : Dist} (hμ : Law μ) (H : Graph) {f : Obs}
    (hf : Bdd f) (hg : Bdd (away H f)) :
    μ f = μ (away H f) + f H * μ (atom H) := by
  have ht : Bdd (atom H) := ⟨(atom_test H).1,1,(atom_test H).2⟩
  have h₁ := hμ.compare hf hg ht (f H) (fun G _ => by unfold away; linarith)
  have h₂ := hμ.compare hg hf ht (-(f H)) (fun G _ => by unfold away; linarith)
  linarith

variable {a : ℕ → Dist} {μ : Dist}

/-- Uniformity over bounded tests with support in finitely many orbits.
The list of representatives can have redundant isomorphic copies. -/
theorem finite_part (ha : ∀ n, Law (a n)) (hμ : Law μ) (h : InLaw a μ)
    (C : ℝ) (hC : 0 < C) (s : Finset Graph) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ f : Obs, InvTest f → (∀ G, |f G| ≤ C) →
      (∀ G, f G ≠ 0 → ∃ H ∈ s, ∃ σ, rename σ G = H) → |a n f - μ f| ≤ ε := by
  induction s using Finset.induction_on generalizing ε with
  | empty =>
    apply Eventually.of_forall
    intro n f _ _ hf
    have h0 : f = fun _ => 0 := by
      funext G
      by_contra hg
      obtain ⟨H,hH,_⟩ := hf G hg
      exact notMem_empty H hH
    simpa [h0, (ha n).const, hμ.const] using he.le
  | @insert H s _ ih =>
    have hl := Metric.tendsto_nhds.mp (h H) _ (div_pos (half_pos he) hC)
    filter_upwards [ih _ (half_pos he), hl] with n hn hn'
    intro f hi hu hs
    have hi' : InvTest (away H f) := by
      intro σ G
      simp only [away, hi σ, (atom_test H).1 σ]
    have hu' : ∀ G, |away H f G| ≤ C := by
      intro G
      rcases away_cases H G hi with hz | ⟨hz,_⟩
      · simpa [hz] using hC.le
      · rw [hz]; exact hu G
    have hpart := hn _ hi' hu' (by
      intro G hne
      obtain ⟨hG,hnH⟩ := (away_cases H G hi).resolve_left hne
      obtain ⟨J,hJ,hσ⟩ := hs G (hG ▸ hne)
      exact ⟨J,(mem_insert.mp hJ).resolve_left (fun e => hnH (e ▸ hσ)),hσ⟩)
    rw [Real.dist_eq] at hn'
    have hterm : |f H * (a n (atom H) - μ (atom H))| ≤ ε/2 := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (hu H) (abs_nonneg _)).trans
        ((lt_div_iff₀ hC).mp hn').le
    have hf : Bdd f := ⟨hi,C,hu⟩
    have hg : Bdd (away H f) := ⟨hi',C,hu'⟩
    rw [split_atom (ha n) H hf hg, split_atom hμ H hf hg]
    rw [abs_le] at hterm hpart ⊢
    constructor <;> linarith

end VertexSample.Atoms
