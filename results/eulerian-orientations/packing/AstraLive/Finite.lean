import AstraLive.ExtBound
import AstraLive.Supply

noncomputable section
open scoped Classical
open CircuitPorts Finset
namespace PortLink

variable {V : Type} [Fintype V] {r : ℕ}

theorem interval_extension (e : Pairing (Port V r)) (M L K B A T : ℕ)
    (q a z δ s : ℝ)
    (h : L+1 = 2*A ∧ B+1 = 2*T ∧ 0 < A ∧ A ≤ T ∧
      q+1 = (2:ℝ)*r ∧ 3 ≤ q ∧ 1 < a ∧ a ≤ q ∧
      0 ≤ z ∧ z ≤ 1 ∧ 0 < δ ∧ 8*δ*B ≤ 1 ∧ 0 < Fintype.card V ∧ 0 ≤ s ∧
      2*(q+1)*(((M*L : ℕ) : ℝ)*δ + stock e univ 0 B q⁻¹) ≤
        (q-a)*Fintype.card V*δ ∧
      s + K*(B:ℝ)*δ + 8*δ*B*stock e univ 0 B q⁻¹ +
          (T-A : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/A*(q⁻¹)^A ≤
        ∑ j ∈ Ico (2*A) (2*T), z^j / (2 * (j:ℝ)))
    (c : Port V r → Bool) (hc : (verts c).card ≤ M*L) :
    (Real.exp s - Real.exp (2*s) / (2:ℝ)^K) ≤ extension_sum e L K B (q⁻¹*z) c := by
  obtain ⟨hL,hB,hA,hT,hd,hq,ha,haq,hz,hz',hδ,hsm,hn,hs,hdel,hmain⟩ := h
  have q0 : 0 < q := by linarith
  have del : 2*(q+1)*((verts c).card*δ + stock e univ 0 B q⁻¹) ≤
      (q-a)*Fintype.card V*δ := by
    refine le_trans ?_ hdel
    gcongr
  obtain ⟨U,hU,hl,hS⟩ := supply e (verts c) L B A T hL hB hA hT q a z δ
    hd hq ha haq hz hz' hδ hsm hn del
  refine extension_bound e U L K B (q⁻¹*z) δ s (by positivity) hδ.le hs ?_ ?_ c ?_
  · intro i
    refine le_trans ?_ (hl i)
    exact sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (by positivity) hz') _
  · exact le_of_add_le_add_right (le_of_add_le_add_right
      (le_of_add_le_add_right (hmain.trans hS)))
  · exact disjoint_left.mpr fun _ hi hu => (mem_compl.mp (hU hu)) hi

private theorem constants (e : Pairing (Port V r)) (M L K B A T : ℕ)
    (q a z δ s : ℝ)
    (h : L+1 = 2*A ∧ B+1 = 2*T ∧ 0 < A ∧ A ≤ T ∧
      q+1 = (2:ℝ)*r ∧ 3 ≤ q ∧ 1 < a ∧ a ≤ q ∧
      0 ≤ z ∧ z ≤ 1 ∧ 0 < δ ∧ 8*δ*B ≤ 1 ∧ 0 < Fintype.card V ∧ 0 ≤ s ∧
      2*(q+1)*(((M*L : ℕ) : ℝ)*δ + stock e univ 0 B q⁻¹) ≤
        (q-a)*Fintype.card V*δ ∧
      s + K*(B:ℝ)*δ + 8*δ*B*stock e univ 0 B q⁻¹ +
          (T-A : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/A*(q⁻¹)^A ≤
        ∑ j ∈ Ico (2*A) (2*T), z^j / (2 * (j:ℝ))) :
    0 < q ∧ (1 / ((2:ℝ)*r-1)) = q⁻¹ ∧ 0 < Fintype.card V := by
  obtain ⟨_,_,_,_,hd,hq,_,_,_,_,_,_,hn,_⟩ := h
  exact ⟨by linarith,by rw [← hd,add_sub_cancel_right,one_div],hn⟩

theorem initial (e : Pairing (Port V r)) (L K B A T : ℕ)
    (q a δ s : ℝ)
    (h : L+1 = 2*A ∧ B+1 = 2*T ∧ 0 < A ∧ A ≤ T ∧
      q+1 = (2:ℝ)*r ∧ 3 ≤ q ∧ 1 < a ∧ a ≤ q ∧
      0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 ∧ 0 < δ ∧ 8*δ*B ≤ 1 ∧ 0 < Fintype.card V ∧ 0 ≤ s ∧
      2*(q+1)*(((0*L : ℕ) : ℝ)*δ + stock e univ 0 B q⁻¹) ≤
        (q-a)*Fintype.card V*δ ∧
      s + K*(B:ℝ)*δ + 8*δ*B*stock e univ 0 B q⁻¹ +
          (T-A : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/A*(q⁻¹)^A ≤
        ∑ j ∈ Ico (2*A) (2*T), (1:ℝ)^j / (2 * (j:ℝ))) :
    (Real.exp s - Real.exp (2*s) / (2:ℝ)^K) ≤ packMean e K B := by
  let c : Port V r → Bool := fun _ => false
  have hv : (verts c).card ≤ 0*L := by simp [verts,c]
  have h₀ := interval_extension e 0 L K B A T q a 1 δ s h c hv
  obtain ⟨hq,he,_⟩ := constants _ _ _ _ _ _ _ _ _ _ _ _ h
  rw [mul_one] at h₀
  refine h₀.trans ?_
  let S := univ.filter (Extension e L K B c)
  let D := univ.filter (EdgeCaps e K B)
  rw [capped_expansion,extension_sum]
  simp_rw [he]
  rw [← sum_subtype S (p := Extension e L K B c) (by simp [S]) (fun d => (q⁻¹)^(verts d).card),
    ← sum_subtype D (p := EdgeCaps e K B) (by simp [D]) (fun d => (q⁻¹)^(verts d).card)]
  exact sum_le_sum_of_subset_of_nonneg (fun d hd =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2.1⟩) (by intros; positivity)

theorem step (e : Pairing (Port V r)) (M L K B A T J t : ℕ)
    (q a δ s : ℝ)
    (h : L+1 = 2*A ∧ B+1 = 2*T ∧ 0 < A ∧ A ≤ T ∧
      q+1 = (2:ℝ)*r ∧ 3 ≤ q ∧ 1 < a ∧ a ≤ q ∧
      0 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1 ∧ 0 < δ ∧ 8*δ*B ≤ 1 ∧ 0 < Fintype.card V ∧ 0 ≤ s ∧
      2*(q+1)*(((M*L : ℕ) : ℝ)*δ + stock e univ 0 B q⁻¹) ≤
        (q-a)*Fintype.card V*δ ∧
      s + K*(B:ℝ)*δ + 8*δ*B*stock e univ 0 B q⁻¹ +
          (T-A : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/A*(q⁻¹)^A ≤
        ∑ j ∈ Ico (2*A) (2*T), (1:ℝ)^j / (2 * (j:ℝ)))
    (ht : t ≤ Fintype.card V)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hB : t * (B : ℝ) / Fintype.card V ≤ (1 - p) * J)
    (hs : 0 ≤ survival (Fintype.card V) t M L K J p)
    (G : ∀ D : Finset V, State {v // v ∉ D} r → Pairing (Port (↥D) r))
    (hG : ∀ D o, Induced e D o (G D o)) :
    survival (Fintype.card V) t M L K J p * (packMean e M L * (Real.exp s - Real.exp (2*s) / (2:ℝ)^K)) ≤
    (∑ D ∈ (Finset.univ : Finset V).powersetCard t,
      (∑ o : State {v // v ∉ D} r, (2 : ℝ) ^ Nat.card (Closed e D o) *
        packMean (G D o) K J) / Fintype.card (State {v // v ∉ D} r)) /
      Nat.choose (Fintype.card V) t := by
  obtain ⟨hq,he,hn⟩ := constants _ _ _ _ _ _ _ _ _ _ _ _ h
  refine le_trans ?_ (carry e M L K B J t hn ht p hp hp' hB G hG)
  apply mul_le_mul_of_nonneg_left _ hs
  rw [capped_expansion,sum_mul]
  apply sum_le_sum
  intro c _
  have h₀ := interval_extension e M L K B A T q a 1 δ s h c.val (cap_size e M L c.property)
  rw [mul_one] at h₀
  unfold mass addMass
  simp_rw [mass,he]
  exact mul_le_mul_of_nonneg_left h₀ (by positivity)

private theorem packing_weight (e : Pairing (Port V r)) (u q : ℝ)
    (he : 1 / ((2:ℝ)*r-1) = q⁻¹)
    (c : Port V r → Bool) (hc : Packing e c) :
    penalty u c * (∏ v, siteWeight (fun i => c (v,i))) =
      (q⁻¹ * Real.exp (-u))^(verts c).card := by
  have level (v : V) : (∑ i : Slot r, if c (v,i) then (1:ℝ) else 0) / 2 =
      if v ∈ verts c then (1:ℝ) else 0 := by
    rw [sum_boole]
    rcases (simple_count _).mp (hc.2 v) with h|h
    · have hn : v ∉ verts c := by
        intro hv
        obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
        exact (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).ne' h
      rw [ite_eq_right hn]
      change (univ.filter (fun i => c (v,i) = true)).card = 0 at h
      simp [h]
    · have hv : v ∈ verts c := by
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter (fun i => c (v,i) = true)).card
          by rw [h]; norm_num)
        exact mem_filter.mpr ⟨mem_univ _,i,(mem_filter.mp hi).2⟩
      change (univ.filter (fun i => c (v,i) = true)).card = 2 at h
      simp [h,hv]
  have cost : penalty u c = (Real.exp (-u))^(verts c).card := by
    unfold penalty
    simp_rw [level]
    rw [sum_boole,filter_mem_eq_inter,univ_inter,mul_comm,Real.exp_nat_mul]
  have wt : (∏ v, siteWeight (fun i => c (v,i))) = (q⁻¹)^(verts c).card := by
    rw [← prod_const,verts,prod_filter]
    apply prod_congr rfl
    intro v _
    by_cases h : ∀ i, c (v,i) = false
    · simp [siteWeight,h]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      have ex : ∃ i, c (v,i) = true := ⟨i,by simpa using hi⟩
      simp [siteWeight,h,ex,he]
  rw [cost,wt,mul_pow,mul_comm]

private theorem joined_sum (e : Pairing (Port V r)) (M L K B : ℕ)
    (q u : ℝ) (hq : 0 < q) (he : 1 / ((2:ℝ)*r-1) = q⁻¹) :
    let x := q⁻¹ * Real.exp (-u)
    (∑ c : {c // EdgeCaps e M L c}, x^(verts c.val).card *
      extension_sum e L K B x c.val) ≤ Q e u := by
  intro x
  have hx : 0 ≤ x := by unfold x; positivity
  let w := fun c : {c // Packing e c} => x^(verts c.val).card
  have union (a : Augment e M L K B) := parts_union e a.1.val a.2.val
    a.1.property.1 a.2.property.1.1 a.2.property.2.1
  let f : Augment e M L K B ↪ {c // Packing e c} :=
    ⟨fun a => ⟨joinBits a.1.val a.2.val,(union a).1⟩,fun a b h =>
      recover_parts e M L K B (congrArg Subtype.val h)⟩
  refine le_trans (b := ∑ c ∈ univ.map f, w c) ?_ ?_
  · rw [sum_map,Fintype.sum_sigma]
    apply le_of_eq
    apply sum_congr rfl
    intro c _
    rw [extension_sum,mul_sum]
    apply sum_congr rfl
    intro d _
    change _ = x^(verts (joinBits c.val d.val)).card
    have hv : (verts (joinBits c.val d.val)).card = (verts c.val).card + (verts d.val).card :=
      (union ⟨c,d⟩).2.2
    rw [hv,pow_add]
  · refine le_trans ?_ (packing_le_Q e u)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (s := univ.map f) (t := univ)
      (f := w) (subset_univ _) (fun _ _ _ => pow_nonneg hx _)) ?_
    exact le_of_eq (sum_congr rfl fun c _ => (packing_weight e u q he c.val c.property).symm)

private theorem old_cost (q u : ℝ) (hu : 0 ≤ u) (hq : 0 < q) (m k : ℕ) (hk : k ≤ m) :
    Real.exp (-u * m) * (q⁻¹)^k ≤ (q⁻¹ * Real.exp (-u))^k := by
  have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (Real.exp (-u * m))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_pos.mpr hq).le k)
  apply Real.exp_le_exp.mpr
  rw [mul_comm (k : ℝ) (-u)]
  exact mul_le_mul_of_nonpos_left hkm (neg_nonpos.mpr hu)

theorem terminal (e : Pairing (Port V r)) (M L K B A T : ℕ)
    (q a δ s u : ℝ) (hu : 0 ≤ u)
    (h : L+1 = 2*A ∧ B+1 = 2*T ∧ 0 < A ∧ A ≤ T ∧
      q+1 = (2:ℝ)*r ∧ 3 ≤ q ∧ 1 < a ∧ a ≤ q ∧
      0 ≤ (Real.exp (-u)) ∧ (Real.exp (-u)) ≤ 1 ∧ 0 < δ ∧ 8*δ*B ≤ 1 ∧ 0 < Fintype.card V ∧ 0 ≤ s ∧
      2*(q+1)*(((M*L : ℕ) : ℝ)*δ + stock e univ 0 B q⁻¹) ≤
        (q-a)*Fintype.card V*δ ∧
      s + K*(B:ℝ)*δ + 8*δ*B*stock e univ 0 B q⁻¹ +
          (T-A : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/A*(q⁻¹)^A ≤
        ∑ j ∈ Ico (2*A) (2*T), (Real.exp (-u))^j / (2 * (j:ℝ))) :
    Real.exp (-u * ((M*L : ℕ) : ℝ)) * packMean e M L * (Real.exp s - Real.exp (2*s) / (2:ℝ)^K) ≤ Q e u := by
  obtain ⟨hq,he,_⟩ := constants _ _ _ _ _ _ _ _ _ _ _ _ h
  refine le_trans ?_ (joined_sum e M L K B q u hq he)
  rw [capped_expansion,mul_sum,sum_mul]
  apply sum_le_sum
  intro c _
  rw [he]
  have hc := cap_size e M L c.property
  have h₀ := interval_extension e M L K B A T q a (Real.exp (-u)) δ s h c.val hc
  exact (mul_le_mul_of_nonneg_left h₀ (by positivity :
    0 ≤ Real.exp (-u * ((M*L : ℕ):ℝ)) * (q⁻¹)^(verts c.val).card)).trans
      (mul_le_mul_of_nonneg_right (old_cost q u hu hq (M*L) _ hc)
        (sum_nonneg (fun d _ => pow_nonneg (by positivity) _)))

end PortLink
