import AstraLive.Exposure
import AstraLive.Transfer
import AstraLive.Complete

noncomputable section
open Filter
namespace VertexSample
open TransferAux

theorem sample_rank {r : ℕ} {μ : Dist} (hr : Ranked r μ)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) : Ranked r (sample p μ) := by
  intro f hf
  unfold project sample
  rw [show K p (fun G => f (trim r G)) = (fun G => K p f (trim r G)) from
    funext (K_trim p f r)]
  exact hr _ (K_bdd hp hp' hf)

theorem forward {a : ℕ → Dist} {μ : Dist} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (h : TV a μ) : TV (fun n => sample p (a n)) (sample p μ) := by
  intro C hC ε he
  filter_upwards [h C hC ε he] with n hn
  exact fun f hi hu => hn _ (K_inv p hi) (K_bound hp hp' f C hu)

namespace Recover

/-- Cross comparison covers a Cauchy sequence (a = b) and convergence
to a prescribed law (b constant) with the same proof. -/
def Near (a b : ℕ → Dist) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
    ∀ f : Obs, InvTest f → (∀ G, |f G| ≤ C) → |a n f - b m f| ≤ ε

variable {a b : ℕ → Dist} {μ : Dist} {r : ℕ} {p : ℝ}

theorem near_const : Near a (fun _ => μ) ↔ TV a μ := by
  constructor
  · intro h C hC ε he
    obtain ⟨N, hN⟩ := h C hC ε he
    exact eventually_atTop.mpr ⟨N, fun n hn => hN n hn N le_rfl⟩
  · intro h C hC ε he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h C hC ε he)
    exact ⟨N, fun n hn _ _ => hN n hn⟩

/-- A single late law supplies one cutoff for both sequences. -/
theorem tight_both (h : Near a b) (hb : ∀ n, Law (b n)) (ε : ℝ) (he : 0 < ε) :
    ∃ M N : ℕ, ∀ n ≥ N, a n (tail M) ≤ ε ∧ b n (tail M) ≤ ε := by
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨N,hN⟩ := h 1 zero_lt_one (ε/3) h3
  obtain ⟨M,hM⟩ := (hb N).tight (ε/3) h3
  refine ⟨M,N,fun n hn => ?_⟩
  have h₁ := abs_le.mp (hN n hn N le_rfl _ (tail_test M).1 (tail_test M).2)
  have h₂ := abs_le.mp (hN n hn n hn _ (tail_test M).1 (tail_test M).2)
  constructor <;> linarith

theorem input_tight (hp : 0 < p) (hp' : p ≤ 1)
    (ha : ∀ n, Law (a n)) (hb : ∀ n, Law (b n))
    (hra : ∀ n, Ranked r (a n)) (hrb : ∀ n, Ranked r (b n))
    (h : Near (fun n => sample p (a n)) (fun n => sample p (b n)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ M N : ℕ, ∀ n ≥ N, a n (tail M) ≤ ε ∧ b n (tail M) ≤ ε := by
  have hpos := half_pos (pow_pos hp r)
  obtain ⟨m,N,hN⟩ := tight_both h (fun n => sample_law hp hp' (hb n)) _
    (mul_pos hpos he)
  obtain ⟨M,hM⟩ := lift_tail hp hp' r m
  exact ⟨M,N,fun n hn => ⟨le_of_mul_le_mul_left
    ((hM _ (ha n) (hra n)).trans (hN n hn).1) hpos,
    le_of_mul_le_mul_left ((hM _ (hb n) (hrb n)).trans (hN n hn).2) hpos⟩⟩

def cut (m : ℕ) (f : Obs) (G : Graph) : ℝ :=
  if m < (verts G).card then 0 else f G

variable {C : ℝ} {f : Obs}

theorem cut_bdd (m : ℕ) (hi : InvTest f) (hu : ∀ G, |f G| ≤ C) :
    Bdd (cut m f) := by
  refine ⟨?_, C, ?_⟩
  · intro σ G
    simp only [cut, order_inv, hi σ]
  · intro G
    unfold cut
    split
    · exact (abs_zero (α := ℝ)).le.trans ((abs_nonneg _).trans (hu G))
    · exact hu G

theorem cut_cost (hμ : Law μ) (m : ℕ) (hi : InvTest f) (hu : ∀ G, |f G| ≤ C) :
    |μ f - μ (cut m f)| ≤ C * μ (tail m) := by
  have hc := cut_bdd m hi hu
  have hf : Bdd f := ⟨hi,C,hu⟩
  have h₁ := hμ.compare hf hc (tail_bdd m) C (fun G _ => by
    unfold tail cut
    split <;> simp [(abs_le.mp (hu G)).2])
  have h₂ := hμ.compare hc hf (tail_bdd m) C (fun G _ => by
    unfold tail cut
    split
    · linarith only [(abs_le.mp (hu G)).1]
    · simp)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Project before undoing the sample. The resulting test is bounded on
*all* inputs, even though the inverse estimate assumes a rank bound. -/
theorem undo (hp : 0 < p) (m : ℕ) (hi : InvTest f) (hu : ∀ G, |f G| ≤ C)
    (hr : Ranked r μ) :
    sample p μ (fun G => K p⁻¹ (cut m f) (trim r G)) = μ (cut m f) := by
  unfold sample
  rw [show K p (fun G => K p⁻¹ (cut m f) (trim r G)) =
      (fun G => cut m f (trim r G)) by
    funext G
    rw [K_trim, K_comp, mul_inv_cancel₀ hp.ne', K_one]]
  exact hr _ (cut_bdd m hi hu)

theorem scaled_row (hC : 0 < C) (m : ℕ) (x : ℝ) (hx : 1 ≤ x) (hr : x^r < 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ f : Obs, (∀ G, |f G| ≤ C) →
      ∀ G, |K x (cut m f) (trim r G)| ≤ D := by
  obtain ⟨B,hB,hrow⟩ := inverse_row x r hx hr m
  refine ⟨B*C, mul_pos hB hC, ?_⟩
  intro g hg G
  let u : Obs := fun H => cut m g H / C
  have hu : ∀ H, |u H| ≤ 1 := by
    intro H
    dsimp [u]
    rw [abs_div, abs_of_pos hC, div_le_iff₀ hC, one_mul]
    unfold cut
    split
    · exact (abs_zero (α := ℝ)).le.trans hC.le
    · exact hg H
  have hrow' := hrow u hu (fun H h => by simp [u, cut, h]) (trim r G)
    (fun _ he => (Finset.mem_filter.mp he).2)
  have heq : K x u (trim r G) = K x (cut m g) (trim r G) / C := by
    simp only [K, u, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  rw [heq, abs_div, abs_of_pos hC] at hrow'
  exact (div_le_iff₀ hC).mp hrow'

end Recover
end VertexSample
