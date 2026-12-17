import AstraLive.Adjust

namespace URec.Ratio

open Filter Set Topology

theorem phase {r : ℕ → ℂ} (hl : Lag r 1)
    (ht : Tendsto (fun n => ‖r n‖) atTop (𝓝 1))
    (ζ : ℂ) (hn : ‖ζ‖ = 1)
    (dense : ∀ b : ℂ, ‖b‖ = 1 → ∀ U ∈ 𝓝 (1:ℂ), ∃ j : ℕ, ζ^j*b ∈ U)
    (U : Set ℂ) (hu : U ∈ 𝓝 1) :
    Syndetic (fun n => r n * ζ^n ∈ U) := by
  by_contra bad
  unfold Syndetic at bad
  push Not at bad
  choose start miss using bad
  let k (n : ℕ) := start (2*n) + n
  have kt : Tendsto k atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left n _) tendsto_id
  let q (n : ℕ) := r (k n) * ζ^(k n)
  have hq : Tendsto (fun n => ‖q n‖) atTop (𝓝 1) := by
    simpa [q,norm_mul,norm_pow,hn,Function.comp_def] using ht.comp kt
  have bd : ∀ᶠ n in atTop, q n ∈ Metric.closedBall (0:ℂ) 2 := by
    filter_upwards [hq.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))] with n h
    simpa [Metric.mem_closedBall] using (show ‖q n‖ ≤ 2 from le_of_lt h)
  obtain ⟨b,_,φ,hφ,hb⟩ := (isCompact_closedBall (0:ℂ) 2).tendsto_subseq' bd.frequently
  have eq : ‖b‖ = 1 := tendsto_nhds_unique hb.norm (hq.comp hφ.tendsto_atTop)
  obtain ⟨j,hj⟩ := dense b eq (interior U) (interior_mem_nhds.mpr hu)
  have lim : Tendsto (fun n => r (k (φ n)+j) * ζ^(k (φ n)+j)) atTop (𝓝 (ζ^j*b)) := by
    have h := (((hl.2 j).comp (kt.comp hφ.tendsto_atTop)).mul_const (ζ^j)).mul hb
    rw [one_pow,one_mul] at h
    apply h.congr'
    filter_upwards [(kt.comp hφ.tendsto_atTop).eventually hl.1] with n hh
    change r (k (φ n)) ≠ 0 at hh
    change (r (k (φ n)+j) / r (k (φ n))) * ζ^j * (r (k (φ n))*ζ^(k (φ n))) = _
    rw [pow_add ζ (k (φ n)) j]
    field_simp <;> ring
  obtain ⟨n,hj',hm⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop j)).and
    (lim.eventually (isOpen_interior.mem_nhds hj))).exists
  apply miss (2*φ n) ⟨φ n+j,by omega⟩
  change r (start (2*φ n)+(φ n+j)) * ζ^(start (2*φ n)+(φ n+j)) ∈ U
  rw [← Nat.add_assoc]
  exact interior_subset hm

end URec.Ratio
