import AstraLive.MellinParity
import AstraLive.EvenExpansion
import AstraLive.HilbertSingle
import AstraLive.RadialLog

/-! Use the ordinary radius, keeping smoothness in the signed radius
and relying on parity instead of a smooth extension in the squared radius. -/
noncomputable section
namespace YoungRuns

open Set Filter
open scoped Topology ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {f : ℝ × ℝ → E} {g : ℝ → E}

def squareY (f : ℝ × ℝ → E) (p : ℝ × ℝ) := f (p.1,p.2^2)

omit [CompleteSpace E] in
theorem smooth_squareY (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (squareY f) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.pow 2))

theorem divSecond_squareY (hf : ContDiff ℝ ∞ f) :
    divSecond (divSecond (squareY f)) = squareY (divSecond f) := by
  have hs := smooth_squareY hf
  have hd := smooth_divSecond hs
  have hu := smooth_squareY (smooth_divSecond hf)
  have h₁ (x y : ℝ) : divSecond (squareY f) (x,y) = y • squareY (divSecond f) (x,y) := by
    have hc := hd.continuous
    have ht := hu.continuous
    refine cancel_parameter (f := fun z => divSecond (squareY f) (x,z))
      (g := fun z => z • squareY (divSecond f) (x,z)) (by fun_prop) (by fun_prop) ?_ y
    intro z
    have he := divSecond_spec hs x z
    change f (x,z^2) = f (x,(0 : ℝ)^2) + _ at he
    rw [zero_pow (by decide : 2 ≠ 0), divSecond_spec hf x (z^2), add_right_inj] at he
    rw [← he, sq z, mul_smul]
    simp only [squareY, sq]
  funext p
  obtain ⟨x,y⟩ := p
  have hc := (smooth_divSecond hd).continuous
  have ht := hu.continuous
  refine cancel_parameter (f := fun z => divSecond (divSecond (squareY f)) (x,z))
    (g := fun z => squareY (divSecond f) (x,z)) (by fun_prop) (by fun_prop) ?_ y
  intro z
  have he := divSecond_spec hd x z
  rw [h₁, h₁, zero_smul, zero_add] at he
  exact he.symm

theorem divSecond_iterate_squareY (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    divSecond^[2*n] (squareY f) = squareY (divSecond^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply divSecond n,
      Function.iterate_succ_apply divSecond 1, Function.iterate_one,
      divSecond_squareY hf, ih (smooth_divSecond hf)]

def outerRadial (f : ℝ × ℝ → E) (g : ℝ → E) (s : ℝ) :=
  g (Real.sqrt s) + mellin (radialWeight 6 (squareY f)) (Real.sqrt s)

theorem even_radial_expansion {v : E} {c d : ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfe : ∀ x y, f (-x,y) = f (x,y))
    (hge : ∀ x, g (-x) = g x) (hc : 0 < c)
    (h : AxisRelation f c d v) :
    ∃ a b, SingleExpansion (outerRadial f g) a b ∧
      (∀ i, i < 3 → b i = 0) ∧ b 3 = (d^3 / (2*c^4)) • v ∧
      a 0 = g 0 + fromParam (fun x => x^5 • f (x,0)) 0 := by
  let D : MellinState E :=
    ⟨radialWeight 6 (squareY f),g,smooth_weight (smooth_squareY hf) 6,hg⟩
  have par : D.Parity 1 := by
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
    · intro x y
      simp [D, radialWeight, squareY, hfe, (show Even 6 from ⟨3,rfl⟩).neg_pow]
    · intro x y
      simp [D, radialWeight, squareY]
    · intro x
      simp [D, hge]
  obtain ⟨a,b,he,hl,hb,ha⟩ := mellin_order 6 (smooth_squareY hf) hg
  obtain ⟨rfl,rfl⟩ := D.expansion.unique he
  refine ⟨_,_,D.expansion.sqrt par.odd_vanish,?_,?_,?_⟩
  · intro i hi
    rw [hl _ (by omega), smul_zero]
  · rw [hb, divSecond_iterate_squareY hf 3]
    change (1/2 : ℝ) • (-(divSecond^[3] f) (0,(0 : ℝ)^2)) = _
    have hi := h.iterate hf hc.ne' 3
    have heq := congrArg (fun w => c⁻¹ • w) hi
    simp only [inv_smul_smul₀ hc.ne'] at heq
    rw [zero_pow (by decide : 2 ≠ 0), heq, ← mul_smul, smul_neg, ← mul_smul, ← neg_smul]
    congr 1
    field_simp
  · simpa [squareY] using ha (by decide)

end YoungRuns
