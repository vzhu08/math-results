import AstraLive.Large

noncomputable section
open scoped Classical
open CircuitPorts Finset
namespace PortLink
variable {V : Type} [Fintype V] {r : ℕ}

variable {E : Type} [Fintype E]

theorem layout {A : Type} [Fintype A] (e : Pairing A) :
    ∃ (B : Type) (_ : Fintype B) (f : B × Bool ≃ A), ∀ j b, e.mate (f (j,b)) = f (j,!b) := by
  let d := Fintype.equivFin A
  let B := {x // d x < d (e.mate x)}
  let f : B × Bool → A := fun p => if p.2 then e.mate p.1.val else p.1.val
  have inj : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,b⟩ ⟨⟨y,hy⟩,c⟩ h
    cases b <;> cases c <;> simp [f] at h ⊢
    · exact Subtype.ext h
    · rw [h,e.inv] at hx
      exact (lt_asymm hx hy).elim
    · rw [← h,e.inv] at hy
      exact (lt_asymm hy hx).elim
    exact Subtype.ext (e.inv.injective h)
  have sur : Function.Surjective f := by
    intro x
    rcases lt_or_gt_of_ne (d.injective.ne (e.free x).symm) with h|h
    · exact ⟨(⟨x,h⟩,false),rfl⟩
    have g : d (e.mate x) < d (e.mate (e.mate x)) := by rwa [e.inv]
    exact ⟨(⟨_,g⟩,true),e.inv x⟩
  refine ⟨B,inferInstance,Equiv.ofBijective f ⟨inj,sur⟩,?_⟩
  intro j b
  cases b
  · rfl
  exact e.inv _

private theorem circle {A : Type} (R : A → A → Prop) (B : Finset A)
    (hn : B.Nonempty) (step : ∀ p ∈ B, ∃ q ∈ B, R q p) :
    ∃ p l, List.IsChain R (p :: (l ++ [p])) ∧ (p :: l).Nodup ∧ ∀ q ∈ p :: l, q ∈ B := by
  by_contra bad
  have chains (n : ℕ) :
      ∃ p l, List.IsChain R (p :: l) ∧ (p :: l).Nodup ∧ (∀ q ∈ p :: l, q ∈ B) ∧
        l.length = n := by
    induction n with
    | zero =>
      obtain ⟨p,hp⟩ := hn
      exact ⟨p,[],by simp,by simp,by simpa,rfl⟩
    | succ n ih =>
      obtain ⟨p,l,hc,hd,hb,hl⟩ := ih
      obtain ⟨q,hq,h⟩ := step p (hb p (by simp))
      have c := List.isChain_cons_cons.mpr ⟨h,hc⟩
      by_cases hit : q ∈ p :: l
      · obtain ⟨u,w,e⟩ := List.append_of_mem hit
        rw [e] at c hd hb
        have d := List.nodup_append.mp hd
        refine False.elim (bad ⟨q,u,?_,?_,?_⟩)
        · apply List.IsChain.left_of_append (l₂ := w)
          simpa using c
        · exact List.nodup_cons.mpr ⟨fun hm => d.2.2 q hm q (by simp) rfl,d.1⟩
        · intro x hx
          apply hb
          rcases List.mem_cons.mp hx with rfl|hm
          · simp
          exact List.mem_append_left _ hm
      refine ⟨q,p::l,c,List.nodup_cons.mpr ⟨hit,hd⟩,?_,by simp [hl]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h'
      · exact hq
      exact hb x h'
  obtain ⟨p,l,_,hd,hb,hl⟩ := chains B.card
  have le := card_le_card (show (p::l).toFinset ⊆ B from fun x hx =>
    hb x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup hd,List.length_cons,hl] at le
  omega

open PortSpectrum in
private theorem inside (e : Pairing (Port V r)) (B : Finset (Port V r)) (hn : B.Nonempty)
    (step : ∀ p ∈ B, ∃ q ∈ B, (e.mate p).1 = q.1 ∧ e.mate p ≠ q) :
    ∃ c ∈ singles e univ B.card, ∃ p ∈ B, p.1 ∈ verts c := by
  let g : Equiv.Perm (Port V r) := ⟨e.mate,e.mate,e.inv,e.inv⟩
  let f := Function.Embedding.refl (Port V r)
  obtain ⟨p,l,hc,hd,hb⟩ := circle (follows (site f) g) B hn step
  have hlen : (p::l).length ≤ B.card := by
    rw [← List.toFinset_card_of_nodup hd]
    exact card_le_card (fun x hx => hb x (List.mem_toFinset.mp hx))
  have sub : ∃ u : List (Port V r), closed (site f) g u ∧
      (u.map (site f)).Nodup ∧ u.length ≤ B.card ∧ ∀ x ∈ u, x ∈ B := by
    by_cases h : ((p::l).map (site f)).Nodup
    · exact ⟨p::l,hc,h,hlen,hb⟩
    obtain ⟨_,u,w,k,_,he,_,hu,hu',_⟩ :=
      split_walk (site f) g e.inv e.free (p::l) hc h
    rw [← he] at hlen hb
    rw [List.length_rotate,List.length_append] at hlen
    exact ⟨u,hu,hu',by omega,fun x hx => hb _ (List.mem_rotate.mpr
      (List.mem_append_left _ hx))⟩
  obtain ⟨u,hu,hu',lu,hb'⟩ := sub
  obtain ⟨h,eq,le⟩ := word_single e f g (fun _ => rfl) u hu hu'
  refine ⟨_,mem_filter.mpr ⟨mem_univ _,h,subset_univ _,le.trans_le lu⟩,?_⟩
  cases u with
  | nil => exact False.elim hu
  | cons y ys =>
    refine ⟨y,hb' y (by simp),?_⟩
    rw [eq]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,by simp,rfl⟩)

private theorem num (e : Pairing (Port V r)) (q : ℝ) (hq : 1 ≤ q)
    (hd : q+1 = (2:ℝ)*r) (k : ℕ) :
    ((singles e univ k).card:ℝ) * Real.log 2 ≤ Real.log (Q e 0) * q^k := by
  have qp : 0 < q := by linarith
  have b := Real.log_le_log (Real.exp_pos _) (large e k q 0 hd le_rfl)
  rw [Real.log_exp,neg_zero,zero_mul,Real.exp_zero,one_add_one_eq_two,stock_all] at b
  have low : ((singles e univ k).card : ℝ) * (q⁻¹)^k ≤
      ∑ c ∈ singles e univ k, (q⁻¹)^(verts c).card := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun c hc => pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hq) (mem_filter.mp hc).2.2.2
  have a := (mul_le_mul_of_nonneg_right low
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans b
  calc
    _ = ((singles e univ k).card * (q⁻¹)^k * Real.log 2) * q^k := by
      rw [inv_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right a (by positivity)

theorem remove_short (e : Pairing (Port V r)) (f : E × Bool ≃ Port V r)
    (hf : ∀ j b, e.mate (f (j,b)) = f (j,!b))
    (q : ℝ) (hq : 1 ≤ q) (hd : q+1 = (2:ℝ)*r) (K : ℕ) :
    ∃ U : Finset E,
      ((Uᶜ).card:ℝ) * Real.log 2 ≤
        Real.log (Q e 0) * (2*K) * (2*r) * q^(2*K) ∧
      ∀ s : Finset E, s.Nonempty → s.card ≤ K → s ⊆ U →
        ∃ v : V, ∃ j : Slot r, ∀ i : Slot r, (f.symm (v,i)).1 ∈ s ↔ i = j := by
  let C := singles e univ (2*K)
  let T := C.biUnion verts
  let D := (T ×ˢ (univ : Finset (Slot r))).image (fun p => (f.symm p).1)
  refine ⟨Dᶜ,?_,?_⟩
  · rw [compl_compl]
    have tc : T.card ≤ C.card * (2*K) := by
      refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul,← sum_const]
      exact sum_le_sum fun c hc => (mem_filter.mp hc).2.2.2
    have dc : D.card ≤ C.card * (2*K) * (2*r) := by
      refine card_image_le.trans ?_
      rw [card_product,card_univ,show Fintype.card (Slot r) = 2*r by simp [Slot]]
      exact Nat.mul_le_mul_right _ tc
    have dn : (D.card:ℝ) ≤ C.card * (2*(K:ℝ)) * (2*r) := by exact_mod_cast dc
    refine (mul_le_mul_of_nonneg_right dn
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans ?_
    have hn : (C.card:ℝ) * Real.log 2 ≤ Real.log (Q e 0) * q^(2*K) := num e q hq hd _
    linarith only [mul_le_mul_of_nonneg_right hn
      (by positivity : (0:ℝ) ≤ (2*K)*(2*r))]
  intro s hs hl hu
  let B := (s ×ˢ (univ : Finset Bool)).image f
  have be (p : Port V r) : p ∈ B ↔ (f.symm p).1 ∈ s := by
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      rw [f.symm_apply_apply]
      exact (mem_product.mp hi).1
    · exact fun hi => mem_image.mpr ⟨f.symm p,mem_product.mpr ⟨hi,mem_univ _⟩,f.apply_symm_apply _⟩
  have bc : B.card ≤ 2*K := by
    refine card_image_le.trans ?_
    rw [card_product,card_univ,Fintype.card_bool]
    omega
  have bn : B.Nonempty := by
    obtain ⟨i,hi⟩ := hs
    exact ⟨_,mem_image.mpr ⟨(i,false),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩⟩
  by_contra bad
  have more (p : Port V r) (hp : p ∈ B) :
      ∃ q ∈ B, (e.mate p).1 = q.1 ∧ e.mate p ≠ q := by
    have hm : e.mate p ∈ B := by
      obtain ⟨⟨j,b⟩,hh,rfl⟩ := mem_image.mp hp
      rw [hf,be,f.symm_apply_apply]
      exact (mem_product.mp hh).1
    by_contra! h
    apply bad
    refine ⟨(e.mate p).1,(e.mate p).2,fun i => ⟨fun hi => ?_,?_⟩⟩
    · have eq := h ((e.mate p).1,i) ((be _).mpr hi) rfl
      exact (congrArg Prod.snd eq).symm
    · rintro rfl
      exact (be _).mp hm
  obtain ⟨c,hc,p,hp,ht⟩ := inside e B bn more
  have cm : c ∈ C := by
    obtain ⟨_,cs,st,cl⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _,cs,st,cl.trans bc⟩
  exact (mem_compl.mp (hu ((be _).mp hp))) (mem_image.mpr
    ⟨p,mem_product.mpr ⟨mem_biUnion.mpr ⟨c,cm,ht⟩,mem_univ _⟩,rfl⟩)

end PortLink
