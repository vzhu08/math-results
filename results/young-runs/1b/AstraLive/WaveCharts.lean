import AstraLive.ExpansionLift

/-! Pass from integral charts to the abstract product criterion. No
expansion or log coefficient is assumed in WaveCharts. -/
noncomputable section
namespace YoungRuns

variable {V E : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure WaveCharts (embed : V →ₗ[ℂ] E) (test : V → E →L[ℂ] ℂ)
    (L : ℝ → E →L[ℂ] E) (K : ℝ → V → E) (o e : V) (h : V → ℂ) where
  W : ℕ → E →L[ℂ] E
  inj : Function.Injective embed
  range : ∀ x, (∀ m, x ∈ Set.range (W m)) → x ∈ Set.range embed
  T : V → V
  bij : Function.Bijective T
  zero : ∀ y, L 0 (K 0 y) = embed (T y)
  c : ℝ
  d : ℝ
  amp : ℂ
  hc : 0 < c
  hd : 0 < d
  ha : amp ≠ 0
  input : V → ℂ
  ho : input o ≠ 0
  paired : ∀ x y, RadialInput (fun s => test x (K s y)) c d (h x * (amp * input y))
  product : ∀ y, RadialInput (fun s => L s (K s y)) c d ((amp * input y) • embed e)
  weights : ∀ y, EveryWeightChart W (fun s => L s (K s y)) c d

variable {embed : V →ₗ[ℂ] E} {test : V → E →L[ℂ] ℂ} {L : ℝ → E →L[ℂ] E}
    {K : ℝ → V → E} {o e : V} {h : V → ℂ}

theorem WaveCharts.data (ch : WaveCharts embed test L K o e h) :
    ∃ D : WaveData V, D.RankOne ∧ D.Estimates embed test L K ∧
      D.o = o ∧ D.e = e ∧ D.h = h := by
  choose P Q hp hq hq3 hp0 using fun x y => (ch.paired x y).expansion ch.hc
  choose A B ht hb hb3 ha0 using fun y =>
    (ch.product y).lift ch.range ch.hc (ch.weights y)
  let κ : ℂ := ((ch.d^3 / ch.c^4 : ℝ) : ℂ) * ch.amp
  let D : WaveData V := ⟨fun n y => A y n, fun n y => B y n,
    fun n x y => P x y n, fun n x y => Q x y n, o, e, h, κ, ch.input⟩
  have he : D.A 0 = ch.T := funext fun y => ch.inj ((ha0 y).trans (ch.zero y))
  refine ⟨D, ?_, ⟨hp,ht,fun y => (ha0 y).symm,hp0⟩,rfl,rfl,rfl⟩
  refine ⟨he.symm ▸ ch.bij, ?_, fun i x y hi => hq x y i hi, ?_, ?_, ?_, ch.ho⟩
  · intro i y hi
    apply ch.inj
    rw [map_zero]
    exact hb y i hi
  · intro y
    apply ch.inj
    change embed (B y 3) = embed ((κ * ch.input y) • e)
    rw [hb3, map_smul]
    unfold κ
    rw [mul_assoc, mul_smul ((ch.d^3 / ch.c^4 : ℝ) : ℂ), Complex.coe_smul]
  · intro x y
    change Q x y 3 = h x * (κ * ch.input y)
    rw [hq3]
    unfold κ
    rw [← Complex.coe_smul, smul_eq_mul]
    ring
  · have hc := ch.hc
    have hd := ch.hd
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) ch.ha

end YoungRuns
