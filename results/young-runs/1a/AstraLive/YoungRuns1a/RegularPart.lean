import AstraLive.YoungRuns1a.PairedExpansion

namespace YoungRuns1a
open Filter Set YoungRuns
open scoped Topology ContDiff
noncomputable section

theorem smooth_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {g : ℝ → E} (h : ContDiff ℝ ∞ g) :
    ∃ A : ℕ → E, SingleExpansion g A 0 ∧ A 0 = g 0 := by
  let f (n : ℕ) := (smoothQuot^[n]) g
  have he (n : ℕ) : f (n+1) = smoothQuot (f n) := Function.iterate_succ_apply' _ _ _
  have hs (n : ℕ) : ContDiff ℝ ∞ (f n) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [he]; exact smooth_smoothQuot ih
  refine ⟨fun n => f n 0, singleExpansion_rec (f := f) ?_ ?_,rfl⟩
  · intro n s _
    rw [Pi.zero_apply,smul_zero,add_zero,he]
    exact smoothQuot_spec (hs n) s
  · intro n
    have hc : Continuous (fun s => s • f n s) := continuous_id.smul (hs n).continuous
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

/-- The regular part has a smooth extension in each polynomial
weight. The extensions agree on the nonnegative germ only. -/
def RegularPart (u : ℝ → Lattice) :=
  ∀ m : ℕ, ∃ f : ℝ → Lattice, ContDiff ℝ ∞ f ∧ ∀ᶠ s in 𝓝[≥] (0:ℝ),
    ∀ x, (f s).val x = (radius x : ℂ)^m * (u s).val x

variable {u v : ℝ → Lattice}

theorem RegularPart.add (hu : RegularPart u) (hv : RegularPart v) :
    RegularPart (fun s => u s + v s) := by
  intro m
  obtain ⟨f,hf,he⟩ := hu m
  obtain ⟨g,hg,hg'⟩ := hv m
  refine ⟨_,hf.add hg,?_⟩
  filter_upwards [he,hg'] with s h₁ h₂
  intro x
  simp only [Pi.add_apply,lp.coeFn_add,h₁,h₂,mul_add]

theorem RegularPart.scale (hu : RegularPart u) (c : ℂ) :
    RegularPart (fun s => c • u s) := by
  intro m
  obtain ⟨f,hf,he⟩ := hu m
  refine ⟨fun s => c • f s,(contDiff_const (c := c)).smul hf,?_⟩
  filter_upwards [he] with s h₁
  intro x
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,h₁,mul_left_comm c]

theorem RegularPart.expansion (hu : RegularPart u) :
    ∃ A : ℕ → rapidSpace, SingleExpansion u (fun i => (A i).val) 0 ∧ (A 0).val = u 0 := by
  obtain ⟨f,hf,h⟩ := hu 0
  have he : f =ᶠ[𝓝[≥] (0:ℝ)] u := by
    filter_upwards [h] with s hs
    exact lp.ext (funext fun x => by simpa using hs x)
  obtain ⟨A,ha,h₀⟩ := smooth_series hf
  have hr (n : ℕ) : Rapid (A n) := by
    intro m
    obtain ⟨g,hg,hg'⟩ := hu m
    obtain ⟨B,hb,_⟩ := smooth_series hg
    have hd (x : Point) : (B n).val x = (radius x : ℂ)^m * (A n).val x := by
      let T := lp.evalCLM ℂ (fun _ : Point => ℂ) 2 x
      have hx : (fun s => T (g s)) =ᶠ[𝓝[>] (0:ℝ)]
          (fun s => ((radius x : ℂ)^m • T) (f s)) := by
        apply Eventually.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
        filter_upwards [he,hg'] with s hs hg''
        rw [hs]
        exact hg'' x
      exact congrFun (((hb.map T).congr hx).unique (ha.map ((radius x : ℂ)^m • T))).1 n
    refine ⟨‖B n‖,fun R => lp.norm_mono (by norm_num) (fun x => ?_)⟩
    rw [weight_pow,hd,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
      Complex.norm_real,Real.norm_of_nonneg (radius_pos _).le,Real.norm_of_nonneg (cap_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (cap_nonneg _ _) (min_le_left _ _) _) (norm_nonneg _)
  exact ⟨fun n => ⟨A n,hr n⟩,ha.congr (he.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)),
    h₀.trans (he.self_of_nhdsWithin (by simp))⟩

end
end YoungRuns1a
