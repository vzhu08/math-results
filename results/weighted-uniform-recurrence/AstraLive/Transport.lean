import AstraLive.Orbit
import Mathlib.Tactic.FieldSimp

namespace URec.Ratio

open Filter Set Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
  [Module ℂ X] [ContinuousSMul ℂ X] [T2Space X]

open URec.Annulus

def Lag (w : ℕ → ℂ) (c : ℂ) : Prop :=
  (∀ᶠ n in atTop, w n ≠ 0) ∧
  ∀ j, Tendsto (fun n => w (n+j) / w n) atTop (𝓝 (c^j))

theorem lags {w : ℕ → ℂ} {c : ℂ} (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1) / w n) atTop (𝓝 c)) : Lag w c := by
  refine ⟨hw,fun j => ?_⟩
  induction j with
  | zero =>
    rw [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [hw] with n hn
    simp [hn]
  | succ j ih =>
    rw [pow_succ]
    apply (ih.mul (hc.comp (tendsto_add_atTop_nat j))).congr'
    filter_upwards [(tendsto_add_atTop_nat j).eventually hw,hw] with n hj hn
    change w (n+j) / w n * (w (n+j+1) / w (n+j)) = w (n+(j+1)) / w n
    change w (n+j) ≠ 0 at hj
    rw [← Nat.add_assoc]
    field_simp

omit [IsTopologicalAddGroup X] [T2Space X] in
theorem scaled (c : ℂ) (T : X →L[ℂ] X) (x : X) (n : ℕ) :
    (⇑(c • T))^[n] x = c^n • T^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,ContinuousLinearMap.smul_apply,map_smul,smul_smul,
      ← pow_succ',Function.iterate_succ_apply']

theorem transport (T : X →L[ℂ] X) (x : X) {u v a : ℕ → ℂ}
    (hn : ∀ᶠ n in atTop, u n ≠ 0) (hu : WRec u T x) (hv : WRec v T x)
    {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop)
    (lim : ∀ i j, Tendsto (fun n => v (φ n+i+j) / u (φ n+i)) atTop (𝓝 (a j))) :
    WRec a T x := by
  intro U hU
  obtain ⟨V,hV,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨g,hg⟩ := hv V hV
  refine ⟨g,fun m => ?_⟩
  by_contra bad
  let k (j : Fin (g+1)) := m+j.val
  have avoid (j : Fin (g+1)) : ∀ᶠ p : ℂ × X in 𝓝 (a (k j),x),
      p.1 • T^[k j] p.2 ∉ V := by
    have cf : Continuous (fun p : ℂ × X => p.1 • T^[k j] p.2) :=
      continuous_fst.smul ((T.continuous.iterate _).comp continuous_snd)
    exact cf.continuousAt.preimage_mem_nhds
      (hc.isOpen_compl.mem_nhds (fun e => bad ⟨j,hsub e⟩))
  choose A hA B hB sub using fun j => mem_nhds_prod_iff.mp (avoid j)
  have close : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ B j := eventually_all.mpr hB
  obtain ⟨d,hd⟩ := hu _ close
  have ok : ∀ᶠ n in atTop, ∀ i : Fin (d+1), u (φ n + i.val) ≠ 0 ∧
      ∀ j, v (φ n+i.val+k j) / u (φ n+i.val) ∈ A j := by
    apply eventually_all.mpr
    intro i
    exact (((tendsto_add_atTop_nat i.val).comp ht).eventually hn).and
      (eventually_all.mpr fun j => (lim i.val (k j)).eventually (hA j))
  obtain ⟨n,hb⟩ := ok.exists
  obtain ⟨i,hi⟩ := hd (φ n)
  let l := φ n + i.val
  obtain ⟨j,hj⟩ := hg (l+m)
  have hn' : u l ≠ 0 := (hb i).1
  have contra : (v (l+k j) / u l) • T^[k j] (u l • T^[l] x) ∉ V :=
    sub j (a := (v (l+k j) / u l,u l • T^[l] x)) ⟨(hb i).2 j,hi j⟩
  rw [Annulus.comm,smul_smul,div_mul_cancel₀ _ hn',← Function.iterate_add_apply,
    Nat.add_comm (k j) l] at contra
  apply contra
  unfold k
  rw [← Nat.add_assoc]
  exact hj

theorem transfer (w : ℕ → ℂ) (c : ℂ) (hw : ∀ᶠ n in atTop, w n ≠ 0)
    (hc : Tendsto (fun n => w (n+1) / w n) atTop (𝓝 c))
    (T : X →L[ℂ] X) (x : X) (h : WRec w T x) : Recurs (c • T) x := by
  have hv := transport T x (a := fun j => c^j) hw h h tendsto_id
    (fun i j => ((lags hw hc).2 j).comp (tendsto_add_atTop_nat i))
  intro U hu
  simpa only [scaled] using (hv U hu)

end URec.Ratio
