import AstraLive.Trim
import AstraLive.Stationary

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

private theorem npos (r : ℕ) : (Fintype.card (Pairing (Slot r)) : ℝ) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  intro h
  have hn := pairing_count r
  rw [h,zero_mul] at hn
  exact (Nat.mul_pos (Nat.choose_pos (by omega : r ≤ 2*r)) (Nat.factorial_pos r)).ne hn

theorem local_zero (r : ℕ) : localProb (r := r) (fun _ => false) = 1 := by
  have h : ∀ p : Pairing (Slot r), Preserves (fun _ => false) p := fun _ _ => rfl
  rw [localProb,Fintype.card_subtype,filter_true_of_mem (fun p _ => h p),card_univ]
  exact div_self (npos r)

theorem local_flip (u : Slot r → Bool) : localProb (fun i => !u i) = localProb u := by
  have h : Preserves (r := r) (fun i => !u i) = Preserves u := by
    funext p
    simp [Preserves]
  unfold localProb
  simp only [Fintype.card_subtype,h]

private def relabel (σ : Equiv.Perm (Slot r)) (p : Pairing (Slot r)) :
    Pairing (Slot r) where
  mate i := σ (p.mate (σ.symm i))
  inv i := by simp [p.inv _]
  free i h := p.free _ (σ.injective (h.trans (σ.apply_symm_apply i).symm))

private def ren (σ : Equiv.Perm (Slot r)) : Equiv.Perm (Pairing (Slot r)) where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv := by rintro ⟨m,h,f⟩; simp [relabel]
  right_inv := by rintro ⟨m,h,f⟩; simp [relabel]

theorem local_sym (σ : Equiv.Perm (Slot r)) (u : Slot r → Bool) :
    localProb (u ∘ σ) = localProb u := by
  unfold localProb
  congr 2
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (ren σ) ?_
  intro p
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simpa [ren,relabel] using h j
  · intro h i
    simpa [ren,relabel] using h (σ i)

private def same_pair {B : Type} [Fintype B] (p : Pairing (Slot r))
    (f : B × Bool ≃ Slot r) (hf : ∀ j b, p.mate (f (j,b)) = f (j,!b)) :
    {u // Preserves u p} ≃ (B → Bool) := {
    toFun := fun u j => u.1 (f (j, false))
    invFun := fun v => ⟨fun i => v (f.symm i).1, by
      intro i
      obtain ⟨⟨j, b⟩, rfl⟩ := f.surjective i
      change v (f.symm (p.mate (f (j, b)))).1 = v (f.symm (f (j, b))).1
      simp only [hf, f.symm_apply_apply]⟩
    left_inv := by
      intro u
      apply Subtype.ext
      funext i
      obtain ⟨⟨j, b⟩, rfl⟩ := f.surjective i
      change u.1 (f ((f.symm (f (j, b))).1, false)) = u.1 (f (j, b))
      rw [f.symm_apply_apply]
      cases b with
      | false => rfl
      | true =>
        have h := u.2 (f (j, true))
        rw [hf] at h
        exact h
    right_inv := by
      intro v
      funext j
      change v (f.symm (f (j, false))).1 = v j
      rw [f.symm_apply_apply]
  }
private theorem pair_eval (p : Pairing (Slot r)) (x : Bool → ℝ) :
    (∑ u : {u // Preserves u p}, ∏ i, x (u.val i)) = (x false ^ 2 + x true ^ 2)^r := by
  obtain ⟨B,hB,f,hf⟩ := PortLink.layout p
  have hn : Fintype.card B = r := by
    have h := Fintype.card_congr f
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
    omega
  have a : (∏ _ : B, ∑ i : Bool, x i ^ 2) = (x false ^ 2 + x true ^ 2)^r := by
    simp [hn,add_comm]
  rw [← a,Fintype.prod_sum]
  refine Fintype.sum_equiv (same_pair p f hf) _ _ ?_
  intro u
  rw [← Equiv.prod_comp f (fun i => x (u.val i)),Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  have hu := u.property (f (i,false))
  rw [hf] at hu
  rw [Fintype.prod_bool]
  change x (u.val (f (i,true))) * x (u.val (f (i,false))) = x (u.val (f (i,false)))^2
  change u.val (f (i,true)) = u.val (f (i,false)) at hu
  rw [sq,hu]

theorem site_sum {S : Type} [Fintype S] [DecidableEq S] (F : (S → Bool) → ℝ)
    (x : S → Bool → ℝ) : site F x = ∑ c, F c * ∏ i, x i (c i) := by
  unfold site
  congr 1
  exact congrArg (@Finset.univ (S → Bool)) (Subsingleton.elim _ _)

theorem local_site (r : ℕ) (x : Bool → ℝ) :
    site (localProb (r := r)) (fun _ => x) = (x false ^ 2 + x true ^ 2)^r := by
  have h (u : Slot r → Bool) :
      localProb u * (∏ i, x (u i)) =
        (∑ p, if Preserves u p then ∏ i, x (u i) else 0) / Fintype.card (Pairing (Slot r)) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,localProb,Fintype.card_subtype,div_mul_eq_mul_div]
  rw [site_sum]
  simp_rw [h]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  have g (p : Pairing (Slot r)) : (∑ u, if Preserves u p then ∏ i, x (u i) else 0) =
      (x false ^ 2 + x true ^ 2)^r := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp : ∀ u, u ∈ univ.filter (fun u => Preserves u p) ↔
      Preserves u p) (fun u => ∏ i, x (u i))).trans (pair_eval p x)
  simp_rw [g]
  rw [sum_const,card_univ,nsmul_eq_mul,← div_eq_mul_inv,mul_div_cancel_left₀ _ (npos r)]

end PortField
end
