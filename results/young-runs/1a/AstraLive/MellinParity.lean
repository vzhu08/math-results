import AstraLive.RadialParity

/-! The Mellin recursion alternates even and odd functions. Every
odd-order coefficient vanishes, including its logarithmic part. -/
noncomputable section
namespace YoungRuns.MellinState

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {D : MellinState E} {ε : ℝ}

structure Parity (D : MellinState E) (ε : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  fst : ∀ x y, D.f (-x,y) = ε • D.f (x,y)
  snd : ∀ x y, D.f (x,-y) = ε • D.f (x,y)
  reg : ∀ x, D.regular (-x) = ε • D.regular x

omit [CompleteSpace E] in
private theorem odd_zero {v : E} (h : v = -v) : v = 0 := by
  have he : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp he).resolve_left (by norm_num)

theorem Parity.axes (h : D.Parity ε) (s : ℝ) :
    D.axes (-s) = ε • D.axes s := by
  unfold MellinState.axes
  rw [h.reg]
  rcases h.sign with rfl | rfl
  · have hx := fromParam_even (g := fun x => divAxis D.f (x,0))
      ((smooth_divAxis D.smooth).continuous.comp (continuous_id.prodMk continuous_const))
      (fun x => by simpa using divAxis_first D.smooth h.fst x 0) s
    have hy := fromParam_even (g := fun y => divSecond D.f (0,y))
      ((smooth_divSecond D.smooth).continuous.comp (continuous_const.prodMk continuous_id))
      (fun y => by simpa using divSecond_second D.smooth h.snd 0 y) s
    rw [hx, hy, one_smul, one_smul]
  · have hx (x : ℝ) : divAxis D.f (x,0) = 0 :=
      odd_zero (by simpa using divAxis_second D.smooth h.snd x 0)
    have hy (y : ℝ) : divSecond D.f (0,y) = 0 :=
      odd_zero (by simpa using divSecond_first D.smooth h.fst 0 y)
    simp [hx, hy, fromParam]

theorem Parity.next (h : D.Parity ε) : D.advance.Parity (-ε) := by
  refine ⟨?_, divSecond_first (smooth_divAxis D.smooth) (divAxis_first D.smooth h.fst),
    divSecond_second (smooth_divAxis D.smooth) (divAxis_second D.smooth h.snd),
    smoothQuot_parity D.smooth_axes h.axes⟩
  rcases h.sign with rfl | rfl <;> simp

theorem Parity.even (h : D.Parity 1) (n : ℕ) : (advance^[2*n] D).Parity 1 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply' advance (2*n)]
    simpa using ih.next.next

theorem Parity.odd_vanish (h : D.Parity 1) (n : ℕ) :
    D.coeff (2*n+1) = 0 ∧ D.logCoeff (2*n+1) = 0 := by
  have ho : (advance^[2*n+1] D).Parity (-1) := by
    rw [Function.iterate_succ_apply']
    exact (h.even n).next
  have hx := ho.axes 0
  have hy := ho.fst 0 0
  simp only [neg_zero, neg_smul, one_smul] at hx hy
  exact ⟨odd_zero hx, neg_eq_zero.mpr (odd_zero hy)⟩

end YoungRuns.MellinState
