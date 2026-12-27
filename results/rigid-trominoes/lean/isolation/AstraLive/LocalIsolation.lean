import AstraLive.LocalContact
noncomputable section
open Filter Topology LocalPose

theorem RigidTrominoes.localIsolation {ι : Type} [Fintype ι]
    (cells : ι → Finset (ℤ × ℤ)) (pinned : ι → Prop)
    (hcone : ∀ u v w : ι → ℝ,
      (∀ i, pinned i → u i = 0 ∧ v i = 0 ∧ w i = 0) →
      (∀ i j, i ≠ j → ∀ p ∈ cells i, ∀ q ∈ cells j, ∀ t : ℝ, t = 0 ∨ t = 1 →
        (q.1 = p.1 + 1 → q.2 = p.2 →
          u i - w i * ((p.2 : ℝ) + t) ≤ u j - w j * ((p.2 : ℝ) + t)) ∧
        (q.2 = p.2 + 1 → q.1 = p.1 →
          v i + w i * ((p.1 : ℝ) + t) ≤ v j + w j * ((p.1 : ℝ) + t))) →
      ∀ i, u i = 0 ∧ v i = 0 ∧ w i = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v c s : ι → ℝ,
      (∀ i, c i ^ 2 + s i ^ 2 = 1) →
      (∀ i, pinned i → u i = 0 ∧ v i = 0 ∧ c i = 1 ∧ s i = 0) →
      (∀ i, |u i| < ε ∧ |v i| < ε ∧ |c i - 1| < ε ∧ |s i| < ε) →
      (let inside := fun (i : ι) (p : ℤ × ℤ) (x y : ℝ) =>
        let a := c i * (x - u i) + s i * (y - v i) - (p.1 : ℝ)
        let b := c i * (y - v i) - s i * (x - u i) - (p.2 : ℝ)
        0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1
       ∀ i j, i ≠ j → ∀ p ∈ cells i, ∀ q ∈ cells j,
         ∀ x y : ℝ, inside i p x y → ¬ inside j q x y) →
      ∀ i, u i = 0 ∧ v i = 0 ∧ c i = 1 ∧ s i = 0 := by
  let P : (ι → V) → Prop := fun a =>
    (∀ i, (1 + c (a i))^2 + s (a i)^2 = 1) ∧
    (∀ i, pinned i → a i = 0) ∧
    ∀ i j, i ≠ j → ∀ p ∈ cells i, ∀ q ∈ cells j,
      ∀ x y : ℝ, In (a i) p x y → ¬ In (a j) q x y
  have core : ∀ (d : ℕ → ℝ) (w : ℕ → ι → V) (z : ι → V), (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) → Tendsto w atTop (𝓝 z) →
      (∀ n, P (d n • w n)) → z = 0 := by
    intro d w z hd ht hw hp
    have hlim (i : ι) : Tendsto (fun n => w n i) atTop (𝓝 (z i)) :=
      tendsto_pi_nhds.mp hw i
    have hc (i : ι) : c (z i) = 0 :=
      tangent hd ht (hlim i) (fun n => (hp n).1 i)
    have hpin (i : ι) (hi : pinned i) : z i = 0 := by
      have e : (fun n => w n i) = fun _ => 0 := by
        funext n
        have hz : d n • w n i = 0 := (hp n).2.1 i hi
        exact (smul_eq_zero.mp hz).resolve_left (hd n).ne'
      have h := hlim i
      rw [e] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    have he := hcone (fun i => u (z i)) (fun i => v (z i)) (fun i => s (z i))
      (fun i hi => by rw [hpin i hi]; exact ⟨rfl,rfl,rfl⟩)
      (fun i j hne p h₁ q h₂ t ht' =>
        contact hd ht (hlim i) (hlim j) (hc i) (hc j)
          (fun n => (hp n).2.2 i j hne p h₁ q h₂) t ht')
    funext i
    exact Prod.ext (he i).1 (Prod.ext (he i).2.1 (Prod.ext (hc i) (he i).2.2))
  obtain ⟨ε,hε,ha⟩ := rescale P core
  refine ⟨ε,hε,?_⟩
  intro U V' C S hrot hp hsmall hsep
  let a : ι → V := fun i => (U i,V' i,C i-1,S i)
  have hn : ‖a‖ < ε := by
    apply (pi_norm_lt_iff hε).mpr
    intro i
    simpa only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs,a] using hsmall i
  have hc (i : ι) : 1+(C i-1) = C i := by ring
  have hP : P a := by
    refine ⟨?_,?_,?_⟩
    · intro i
      change (1+(C i-1))^2 + S i^2 = 1
      rw [hc i,hrot i]
    · intro i hi
      obtain ⟨hu,hv,hc',hs⟩ := hp i hi
      simp only [a,hu,hv,hc',hs,sub_self]
      rfl
    · intro i j hne p h₁ q h₂ x y
      simp only [In,X,Y,a,u,v,c,s,hc]
      exact hsep i j hne p h₁ q h₂ x y
  intro i
  have hz := congrFun (ha a hn hP) i
  have hz' : C i - 1 = 0 := congrArg c hz
  exact ⟨congrArg u hz,congrArg v hz,sub_eq_zero.mp hz',congrArg s hz⟩

end
