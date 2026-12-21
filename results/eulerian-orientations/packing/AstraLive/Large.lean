import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AstraLive.Prune

noncomputable section
open scoped Classical
open CircuitPorts Finset
namespace PortLink
variable {V : Type} [Fintype V] {r : ℕ}

def short (e : Pairing (Port V r)) (B : ℕ) (m : State V r) :=
  univ.filter fun C : Circuit e (localPairs m) => stripe e m C ∈ singles e univ B

theorem marked_product (e : Pairing (Port V r)) (m : State V r) (u : ℝ) :
    (∑ c : Circuit e (localPairs m) → Bool, Real.exp (-u * ∑ v, visits e m c v)) =
      ∏ C : Circuit e (localPairs m), (1 + Real.exp (-u * ∑ v, atom e m C v)) := by
  let D := Circuit e (localPairs m)
  have split (c : D → Bool) (v : V) :
      visits e m c v = ∑ C : D, if c C then atom e m C v else 0 := by
    rw [← sum_filter]
    let a : Slot r → D := fun i => Quot.mk _ (v,i)
    change (∑ i : Slot r, if c (a i) then (1:ℝ) else 0) / 2 =
      ∑ C ∈ univ.filter (fun C => c C = true),
        (∑ i : Slot r, if decide (a i = C) then (1:ℝ) else 0) / 2
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,sum_comm]
    congr 1
    refine sum_congr rfl ?_
    intro i _
    simp
  let f (C : D) (b : Bool) := Real.exp (-u * (if b then ∑ v, atom e m C v else 0))
  have local_eq (C : D) : (1 + Real.exp (-u * ∑ v, atom e m C v)) =
      ∑ b : Bool, f C b := by simp [f,add_comm]
  simp_rw [local_eq]
  rw [Fintype.prod_sum]
  refine sum_congr rfl ?_
  intro c _
  unfold f
  rw [← Real.exp_sum,← mul_sum]
  simp_rw [split]
  rw [sum_comm]
  congr 2
  apply sum_congr rfl
  intro C _
  by_cases hc : c C = true <;> simp [hc]

private theorem states (V : Type) [Fintype V] (r : ℕ) :
    0 < Fintype.card (State V r) := by
  have aux : 0 < Fintype.card (Pairing (Slot r)) * 2 ^ r := by
    rw [pairing_count]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
  unfold State
  rw [Fintype.card_fun]
  exact pow_pos (Nat.pos_of_mul_pos_right aux) _

theorem short_mean (e : Pairing (Port V r)) (B : ℕ) (q : ℝ)
    (hd : q+1 = (2:ℝ)*r) :
    stock e univ 0 B q⁻¹ ≤
      (∑ m : State V r, ((short e B m).card : ℝ)) / Fintype.card (State V r) := by
  let ok (c : Port V r → Bool) (m : State V r) := ∀ v, Preserves (fun i => c (v,i)) (m v)
  let S := singles e univ B
  have eq (c) (hc : c ∈ S) :
      (q⁻¹)^(verts c).card = (∑ m : State V r, if ok c m then (1:ℝ) else 0) /
          Fintype.card (State V r) := by
    have hp := (mem_filter.mp hc).2.1.1
    have t := compatible_weight e hp
    rw [← hd,add_sub_cancel_right,one_div] at t
    rw [sum_boole,← Fintype.card_subtype]
    rw [← Nat.card_eq_fintype_card] at t ⊢
    exact t.symm
  rw [stock_all,sum_congr (show S = S from rfl) eq]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_comm,← div_eq_mul_inv,← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro m _
  rw [sum_boole]
  apply Nat.cast_le.mpr
  refine le_trans (card_le_card ?_) (card_image_le (s := short e B m) (f := stripe e m))
  intro c hc
  obtain ⟨hc,hok⟩ := mem_filter.mp hc
  have hs := (mem_filter.mp hc).2.1
  obtain ⟨b,he⟩ := compatible_mark e m hs.1.1 hok
  have hp : Packing e (paint e m b) := he.symm ▸ hs.1
  have hm : c ∈ pieces e (paint e m b) := by
    rw [he]
    exact mem_filter.mpr ⟨mem_univ _,hs,le_rfl⟩
  obtain ⟨C,_,hc'⟩ := (piece_iff e m b hp c).mp hm
  exact mem_image.mpr ⟨C,mem_filter.mpr ⟨mem_univ _,hc'.symm ▸ hc⟩,hc'⟩

private theorem mean_exp {A : Type} [Fintype A] (h : 0 < Fintype.card A) (f : A → ℝ) :
    Real.exp ((∑ i, f i) / Fintype.card A) ≤ (∑ i, Real.exp (f i)) / Fintype.card A := by
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr h
  let μ : ℝ := (∑ i, f i) / Fintype.card A
  have hμ : (Fintype.card A : ℝ) * μ = ∑ i, f i := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hn.ne'
  have hs : (∑ i, (f i - μ + 1)) = (Fintype.card A : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hμ, sub_self, zero_add]
  apply (le_div_iff₀ hn).mpr
  calc
    Real.exp μ * (Fintype.card A : ℝ) = (∑ i, (f i - μ + 1)) * Real.exp μ := by
      rw [hs, mul_comm]
    _ = ∑ i, (f i - μ + 1) * Real.exp μ := by
      rw [Finset.sum_mul]
    _ ≤ ∑ i, Real.exp (f i) := by
      refine Finset.sum_le_sum ?_
      intro i _
      apply (le_div_iff₀ (Real.exp_pos μ)).mp
      rw [← Real.exp_sub]
      exact Real.add_one_le_exp _

theorem large (e : Pairing (Port V r)) (B : ℕ) (q u : ℝ)
    (hd : q+1 = (2:ℝ)*r) (hu : 0 ≤ u) :
    Real.exp (stock e univ 0 B q⁻¹ * Real.log (1 + Real.exp (-u * B))) ≤ Q e u := by
  let b := 1 + Real.exp (-u*B)
  have hb : 1 ≤ b := le_add_of_nonneg_right (Real.exp_pos _).le
  have trust : 0 ≤ Real.log b := Real.log_nonneg hb
  let f := fun m => ((short e B m).card : ℝ) * Real.log b
  have step (m : State V r) : Real.exp (f m) ≤
      ∑ c : Circuit e (localPairs m) → Bool, Real.exp (-u * ∑ v, visits e m c v) := by
    rw [marked_product]
    unfold f
    rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hb)]
    let g (C : Circuit e (localPairs m)) := if C ∈ short e B m then b else 1
    have p : ∏ C, g C = b^(short e B m).card := by
      rw [← prod_const]
      exact (prod_filter (fun C => C ∈ short e B m) (fun _ => b)).symm.trans
        (by rw [filter_mem_eq_inter,univ_inter])
    rw [← p]
    apply prod_le_prod₀
    · intro C _
      unfold g
      split <;> linarith
    · intro C _
      unfold g
      split
      · next h =>
        obtain ⟨_,hs,_,hc⟩ := mem_filter.mp (mem_filter.mp h).2
        rw [atom_verts e m C hs.1 univ,univ_inter]
        exact add_le_add le_rfl (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hc) (neg_nonpos.mpr hu)))
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
  refine le_trans ?_ ((mean_exp (states V r) f).trans
    (div_le_div_of_nonneg_right (sum_le_sum (fun m _ => step m)) (Nat.cast_nonneg _)))
  apply Real.exp_le_exp.mpr
  unfold f
  rw [← sum_mul,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (short_mean e B q hd) trust

private theorem code_bound {C : Type} [Fintype C] {M : ℕ}
    (S : (C → Bool) → Prop) (h : ∀ c, S c → Nat.card {i // c i = true} ≤ M) :
    Nat.card {c // S c} ≤ (Fintype.card C + 1)^M := by
  let A := {c // S c}
  have encode (c : A) : ∃ f : Fin M → Option C, ∀ i, c.val i = true ↔ ∃ j, f j = some i := by
    have hcard := h c.val c.property
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card {i // c.val i = true} ≤ Fintype.card (Fin M) by simpa)
    let f := fun j => if h : ∃ i, e i = j then some h.choose.val else none
    refine ⟨f,fun i => ⟨fun hi => ?_,?_⟩⟩
    · let a : {i // c.val i = true} := ⟨i,hi⟩
      refine ⟨e a,?_⟩
      have ha : ∃ b, e b = e a := ⟨a,rfl⟩
      unfold f
      rw [dite_eq_left ha,e.injective ha.choose_spec]
    · rintro ⟨j,hj⟩
      unfold f at hj
      split at hj
      · next hk =>
        have eq := Option.some.inj hj
        exact eq ▸ hk.choose.property
      · contradiction
  choose enc he using encode
  have inj : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [he,he,hab]
  let _ : Fintype A := Fintype.ofFinite _
  have le := Fintype.card_le_of_injective enc inj
  change Nat.card A ≤ _
  rw [Nat.card_eq_fintype_card]
  simpa [Fintype.card_fun] using le

theorem cap_upper (e : Pairing (Port V r)) (M L : ℕ) :
    packMean e M L ≤ (1 + (Fintype.card V : ℝ)*(2*r))^M := by
  have hm (m : State V r) : (Nat.card {c // Capped e m M L c} : ℝ) ≤
      (1 + (Fintype.card V : ℝ)*(2*r))^M := by
    have h := code_bound (M := M) (Capped e m M L) (fun _ hc => hc.2.1)
    have hc := Fintype.card_le_of_surjective (β := Circuit e (localPairs m))
      (fun p : Port V r => (Quot.mk _ p : Circuit e (localPairs m))) (fun _ => Quot.mk_surjective _)
    have h' := h.trans (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) M)
    simp only [Port,Slot,Fintype.card_prod,Fintype.card_fin] at h'
    rw [add_comm]
    exact_mod_cast h'
  unfold packMean
  rw [div_le_iff₀ (Nat.cast_pos.mpr (states V r))]
  refine (sum_le_sum (fun m _ => hm m)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]

end PortLink
