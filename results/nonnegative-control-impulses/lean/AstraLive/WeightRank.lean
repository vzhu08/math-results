import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open ComplexConjugate Filter Topology
noncomputable section
namespace NonnegativeControl.WAux

variable {d n : ℕ}

structure Circle (z : Fin d → ℂ) : Prop where
  inj : Function.Injective z
  neg : ∀ j, (z j).re < 0
  pos : ∀ j, 0 < (z j).im
  unit : ∀ j, ‖z j‖ = 1

theorem of_angles (α : Fin d → ℝ) (hinj : Function.Injective α)
    (ha : ∀ j, 1 / 4 < α j ∧ α j < 1 / 2) :
    Circle (fun j => Complex.exp (↑(2 * Real.pi * α j) * Complex.I)) := by
  have hp := Real.pi_pos
  have h (j) : Real.pi / 2 < 2 * Real.pi * α j ∧ 2 * Real.pi * α j < Real.pi := by
    obtain ⟨hl, hu⟩ := ha j
    constructor <;> nlinarith
  constructor
  · intro i j hij
    have hcos := congrArg Complex.re hij
    simp only [Complex.exp_ofReal_mul_I_re] at hcos
    have hi (a) : 2 * Real.pi * α a ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [(h a).1], (h a).2.le⟩
    exact hinj (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (Real.strictAntiOn_cos.injOn (hi i) (hi j) hcos))
  · intro j
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (h j).1 (by linarith [(h j).2])
  · intro j
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [(h j).1]) (h j).2
  · exact fun _ => Complex.norm_exp_ofReal_mul_I _

def value (w : Fin n → ℝ) (u : ℂ) := ∑ i, (w i : ℂ) * u ^ i.val

def moment (z : Fin d → ℂ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℂ) where
  toFun w := (∑ i, w i, fun j => value w (z j))
  map_add' w v := by
    ext <;> simp [value, add_mul, Finset.sum_add_distrib]
  map_smul' a w := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [Finset.mul_sum]
    · simp [value, Complex.real_smul, Finset.mul_sum, mul_assoc]

theorem moment_eq {z : Fin d → ℂ} {w : Fin n → ℝ} {s : ℝ} {b : Fin d → ℂ} :
    moment z n w = (s,b) ↔ (∑ i, w i) = s ∧ ∀ j, value w (z j) = b j := by
  simp only [moment, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq, funext_iff]

private def node (z : Fin d → ℂ) : Option (Bool × Fin d) → ℂ
  | none => 1
  | some (false, i) => z i
  | some (true, i) => conj (z i)

private theorem node_injective {z : Fin d → ℂ} (hz : Circle z) :
    Function.Injective (node z) := by
  have h1 (i) : z i ≠ 1 := by
    intro h
    have hi := hz.pos i
    simp [h] at hi
  have h2 (i) : conj (z i) ≠ 1 := by
    intro h
    exact h1 i (by simpa using congrArg conj h)
  have h3 (i j) : z i ≠ conj (z j) := by
    intro h
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    linarith [hz.pos i, hz.pos j]
  rintro (_ | ⟨(_ | _), i⟩) (_ | ⟨(_ | _), j⟩) h
  · rfl
  · exact (h1 j h.symm).elim
  · exact (h2 j h.symm).elim
  · exact (h1 i h).elim
  · rw [hz.inj (show z i = z j from h)]
  · exact (h3 i j h).elim
  · exact (h2 i h).elim
  · exact (h3 j i h.symm).elim
  · have hij : z i = z j := by
      have h' : conj (z i) = conj (z j) := h
      simpa using congrArg conj h'
    rw [hz.inj hij]

theorem rank_target (d : ℕ) : Module.finrank ℝ (ℝ × (Fin d → ℂ)) = 2*d+1 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, Nat.mul_comm, Nat.add_comm]

theorem square {z : Fin d → ℂ} (hz : Circle z) :
    Function.Bijective (moment z (2*d+1)) := by
  have hdim : Module.finrank ℝ (Fin (2*d+1) → ℝ) = Module.finrank ℝ (ℝ × (Fin d → ℂ)) := by
    rw [rank_target, Module.finrank_pi, Fintype.card_fin]
  suffices hi : Function.Injective (moment z (2*d+1)) from
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨hs, hb⟩ := (moment_eq (s := 0) (b := 0)).mp hw
  have hall (a) : value w (node z a) = 0 := by
    rcases a with _ | ⟨(_|_),j⟩
    · simp [node, value, ← Complex.ofReal_sum, hs]
    · exact hb j
    · have h : value w (z j) = 0 := hb j
      simpa [node, value] using congrArg conj h
  let e : Option (Bool × Fin d) ≃ Fin (2*d+1) := Fintype.equivFinOfCardEq (by simp)
  let v := node z ∘ e.symm
  have hunit : IsUnit (Matrix.vandermonde v) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact (node_injective hz).comp e.symm.injective
  have hzero : (fun i => (w i : ℂ)) = 0 := by
    apply Matrix.mulVec_injective_of_isUnit hunit
    rw [Matrix.mulVec_zero]
    funext i
    simpa only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, v, Function.comp_apply,
      Pi.zero_apply, mul_comm, value] using hall (e.symm i)
  funext i
  exact Complex.ofReal_injective (by simpa using congrFun hzero i)

def pad (w : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.snoc w 0

def shift (w : Fin n → ℝ) : Fin (n+1) → ℝ := Fin.cons 0 w

theorem value_pad (w : Fin n → ℝ) (u : ℂ) : value (pad w) u = value w u := by
  unfold value
  rw [Fin.sum_univ_castSucc]
  simp [pad]

theorem value_shift (w : Fin n → ℝ) (u : ℂ) : value (shift w) u = value w u * u := by
  unfold value
  rw [Fin.sum_univ_succ]
  simp [shift, pow_succ, Finset.sum_mul, mul_assoc]

theorem sum_pad (w : Fin n → ℝ) : ∑ i, pad w i = ∑ i, w i := by
  rw [Fin.sum_univ_castSucc]
  simp [pad]

theorem sum_shift (w : Fin n → ℝ) : ∑ i, shift w i = ∑ i, w i := by
  rw [Fin.sum_univ_succ]
  simp [shift]

theorem onto {z : Fin d → ℂ} (hz : Circle z) {N : ℕ} (hN : 2*d ≤ N) :
    Function.Surjective (moment z (N+1)) := by
  induction N, hN using Nat.le_induction with
  | base => exact (square hz).2
  | succ m _ ih =>
    rintro ⟨s,b⟩
    obtain ⟨w, hw⟩ := ih (s,b)
    refine ⟨pad w, moment_eq.mpr ?_⟩
    simpa only [sum_pad, value_pad] using (moment_eq.mp hw)

def feasible (z b : Fin d → ℂ) (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ j, value w (z j) = b j}

def strict (z b : Fin d → ℂ) (n : ℕ) : Prop :=
  ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ moment z n w = (1,b)

theorem dimension {z b : Fin d → ℂ} (hz : Circle z) {N : ℕ} (hN : 2*d ≤ N)
    (hp : strict z b (N+1)) :
    let F := feasible z b (N+1)
    let V := Submodule.span ℝ {w : Fin (N+1) → ℝ | ∃ u ∈ F, ∃ v ∈ F, w = u - v}
    Module.finrank ℝ ↥V = N - 2*d := by
  intro F V
  let M := moment z (N+1)
  have eq : V = LinearMap.ker M := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr ((moment_eq.mpr hu.2).trans (moment_eq.mpr hv.2).symm)
    · intro w hw
      obtain ⟨u, hu, hm⟩ := hp
      have he : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 0 < (u + r • w) i := by
        refine eventually_all.mpr fun i => ?_
        have ht : Continuous (fun r : ℝ => u i + r * w i) := by fun_prop
        exact (ht.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (lt_mem_nhds (by simpa using hu i))
      obtain ⟨r, hr, hpos⟩ := (he.and (eventually_mem_nhdsWithin)).exists
      have hr0 : 0 < r := hpos
      have hv : M (u + r • w) = (1,b) := by
        rw [map_add, map_smul, LinearMap.mem_ker.mp hw, smul_zero, add_zero]
        exact hm
      apply (V.smul_mem_iff hr0.ne').mp
      apply Submodule.subset_span
      exact ⟨u + r • w, ⟨fun i => (hr i).le, moment_eq.mp hv⟩,
        u, ⟨fun i => (hu i).le, moment_eq.mp hm⟩, (add_sub_cancel_left u (r • w)).symm⟩
  rw [eq]
  have hdim := M.finrank_range_add_finrank_ker
  have htop : M.range = ⊤ := LinearMap.range_eq_top.mpr (onto hz hN)
  rw [htop, finrank_top, rank_target, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

end NonnegativeControl.WAux
