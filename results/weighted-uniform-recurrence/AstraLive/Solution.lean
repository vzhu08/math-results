import AstraLive.Profiles
import AstraLive.Detector
import Mathlib.Topology.Metrizable.Basic

open Set Topology Filter

namespace URec

theorem shift_witness (w : ℕ → ℂ) (bad : Obstruction w) :
    Continuous shift ∧ (∀ x y, shift (x+y) = shift x + shift y) ∧
    (∀ (c : ℂ) x, shift (c • x) = c • shift x) ∧
    ∃ x : Space, WRec w shift x ∧ ¬ Recurs shift x := by
  have cont : Continuous shift := by
    unfold shift
    fun_prop
  obtain ⟨z, init, freq, failed⟩ := (profile_iff w).mp bad
  refine ⟨cont, fun _ _ => rfl, fun _ _ => rfl, decode z, ?_, ?_⟩
  · intro U hu
    have pre := continuous_decode.continuousAt.preimage_mem_nhds hu
    obtain ⟨q, forces⟩ := controls_prefix pre
    obtain ⟨g, good⟩ := freq q
    refine ⟨g, fun m => ?_⟩
    obtain ⟨i, hi⟩ := good m
    refine ⟨i, ?_⟩
    let n := m+i.val
    let y : Path := fun j => scale (w n) (z (n+j))
    have eq : decode y = w n • shift^[n] (decode z) := by
      funext j
      change unpack (scale (w n) (z (n+j))) = w n • (shift^[n] (decode z)) j
      rw [iterate_shift, unpack_scale]
      rfl
    have h : decode y ∈ U := forces y hi
    rwa [eq] at h
  · intro visits
    apply failed
    intro p
    let f : Space → V := fun x => pack (x 0)
    have fc : Continuous f := by unfold f pack; fun_prop
    have fz : f (decode z) = pin := by
      change z 0 = pin
      exact init
    have neigh : f ⁻¹' Metric.ball pin (eps p) ∈ 𝓝 (decode z) :=
      fc.continuousAt.preimage_mem_nhds (by rw [fz]; exact Metric.ball_mem_nhds _ (eps_pos p))
    obtain ⟨g, good⟩ := visits _ neigh
    refine ⟨g, fun m => ?_⟩
    obtain ⟨i, hi⟩ := good m
    refine ⟨i, ?_⟩
    change dist (pack ((shift^[m+i.val] (decode z)) 0)) pin < eps p at hi
    rw [iterate_shift, Nat.add_zero] at hi
    exact hi

theorem remove {X : Type} [TopologicalSpace X] [SMul ℂ X]
    (w : ℕ → ℂ) (ok : ¬ Obstruction w) (T : X → X) (cont : Continuous T)
    (hom : ∀ (c : ℂ) y, T (c • y) = c • T y)
    (x : X) (probe : Detects x) (recw : WRec w T x) : Recurs T x := by
  intro U hu
  obtain ⟨F, p, cf, init, linear, force⟩ := probe U hu
  let z : Path := fun j => F (T^[j] x)
  have commute : ∀ (c : ℂ) (j : ℕ) y, T^[j] (c • y) = c • T^[j] y := by
    intro c j y
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hom]
  have freq : Weighted w z := by
    intro q
    let W := {y : X | ∀ j : Fin (q+1), dist (F (T^[j.val] y)) (z j.val) < eps q}
    have near : W ∈ 𝓝 x := by
      apply (eventually_all (p := fun j : Fin (q+1) => fun y =>
        dist (F (T^[j.val] y)) (z j.val) < eps q)).mpr
      intro j
      have c := (cf.comp (cont.iterate j.val)).continuousAt (x := x)
      exact c.preimage_mem_nhds (Metric.ball_mem_nhds _ (eps_pos q))
    obtain ⟨g, good⟩ := recw W near
    refine ⟨g, fun m => ?_⟩
    obtain ⟨i, hi⟩ := good m
    refine ⟨i, fun j => ?_⟩
    have h := hi j
    rw [commute, linear, ← Function.iterate_add_apply, Nat.add_comm j.val] at h
    exact h.le
  have returns : Returned z := by
    by_contra bad
    exact ok ((profile_iff w).mpr ⟨z, init, freq, bad⟩)
  obtain ⟨g, good⟩ := returns p
  exact ⟨g, fun m => (good m).imp fun _ h => force _ h⟩

private theorem metric_return {X : Type} [MetricSpace X] [MulAction ℂ X] [ContinuousSMul ℂ X]
    (w : ℕ → ℂ) (ok : ¬ Obstruction w) (T : X → X) (ct : Continuous T)
    (th : ∀ (c : ℂ) x, T (c • x) = c • T x)
    (x : X) (h : WRec w T x)
    (f : X → ℂ) (cf : Continuous f) (nz : f x ≠ 0)
    (fh : ∀ (c : ℂ) y, f (c • y) = c * f y) : Recurs T x := by
  apply remove w ok T ct th x _ h
  apply metric_detector x (fun y => f y / f x)
  · exact cf.div_const _
  · exact div_self nz
  · intro c y
    rw [fh, mul_div_assoc]

private theorem fixed {X : Type} [TopologicalSpace X] (T : X → X) (x : X)
    (fix : T x = x) : Recurs T x := by
  intro U hu
  refine ⟨0, fun m => ⟨0, ?_⟩⟩
  have it : ∀ n, T^[n] x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, fix, ih]
  change T^[m+0] x ∈ U
  rw [it]
  exact mem_of_mem_nhds hu

theorem normed_removal {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (w : ℕ → ℂ) (ok : ¬ Obstruction w) (T : X →L[ℂ] X)
    (x : X) (h : WRec w T x) : Recurs T x := by
  by_cases zero : x = 0
  · apply fixed
    simp [zero]
  obtain ⟨f, _, val⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr zero)
  exact metric_return w ok T T.continuous (fun c y => T.map_smul c y) x h
    f f.continuous (by rw [val]; exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr zero))
    (fun c y => f.map_smul c y)

theorem shift_criterion (w : ℕ → ℂ) :
    (∀ x : Space, WRec w shift x → Recurs shift x) ↔ ¬ Obstruction w := by
  constructor
  · intro recAll bad
    obtain ⟨_, _, _, y, hy, never⟩ := shift_witness w bad
    exact never (recAll y hy)
  intro ok x hw
  by_cases zero : x = 0
  · apply fixed
    rw [zero]
    rfl
  have nz : ∃ j, x j ≠ 0 := by
    by_contra no
    apply zero
    exact funext fun j => Classical.byContradiction fun h => no ⟨j, h⟩
  obtain ⟨j, hj⟩ := nz
  have ct : Continuous shift := by unfold shift; fun_prop
  let _ := TopologicalSpace.metrizableSpaceMetric Space
  by_cases left : (x j).1 = 0
  · have right : (x j).2 ≠ 0 := fun e => hj (Prod.ext left e)
    exact metric_return w ok shift ct (fun _ _ => rfl) x hw
      (fun z => (z j).2) (by fun_prop) right (fun _ _ => rfl)
  exact metric_return w ok shift ct (fun _ _ => rfl) x hw
    (fun z => (z j).1) (by fun_prop) left (fun _ _ => rfl)

end URec
