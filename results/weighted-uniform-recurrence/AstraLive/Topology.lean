import AstraLive.Defs

open Set Topology Filter

namespace URec

theorem eps_pos (q : ℕ) : 0 < eps q :=
  one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg q) one_pos)

theorem controls_prefix {z : Path} {U : Set Path} (hu : U ∈ 𝓝 z) :
    ∃ q, ∀ y : Path, (∀ j : Fin (q+1), dist (y j.val) (z j.val) ≤ eps q) → y ∈ U := by
  classical
  by_contra bad
  have avoid : ∀ q, ∃ y : Path,
      (∀ j : Fin (q+1), dist (y j.val) (z j.val) ≤ eps q) ∧ y ∉ U := by
    intro q
    by_contra h
    exact bad ⟨q, fun y close => Classical.byContradiction fun hn => h ⟨y, close, hn⟩⟩
  choose y close miss using avoid
  have conv : Tendsto y atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply Metric.tendsto_nhds.mpr
    intro δ dpos
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt dpos
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop k] with q hj hq
    have le : eps q ≤ eps k :=
      div_le_div_of_nonneg_left zero_le_one
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) one_pos)
        (add_le_add_left (Nat.cast_le.mpr hq) _)
    exact (close q ⟨j, Nat.lt_succ_of_le hj⟩).trans_lt (le.trans_lt hk)
  obtain ⟨q, hq⟩ := (conv.eventually (show ∀ᶠ u in 𝓝 z, u ∈ U from hu)).exists
  exact miss q hq

def fromPair (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

def unpack (x : V) : ℂ × ℂ := (fromPair x.1, fromPair x.2)

def pack (x : ℂ × ℂ) : V := ((x.1.re, x.1.im), (x.2.re, x.2.im))

def decode (z : Path) : Space := fun j => unpack (z j)

theorem continuous_decode : Continuous decode := by
  have pair : Continuous fromPair := by
    change Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ))
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  unfold decode unpack
  fun_prop

theorem unpack_scale (c : ℂ) (x : V) : unpack (scale c x) = c • unpack x := by
  rfl

theorem iterate_shift (x : Space) (n j : ℕ) : (shift^[n] x) j = x (n+j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift^[n] x) (j+1) = _
    rw [ih]
    exact congrArg x (by omega)

end URec
