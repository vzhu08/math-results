import AstraLive.Prune

noncomputable section
open scoped Classical
open CircuitPorts Finset
namespace PortLink

variable {V : Type} [Fintype V] {r : ℕ}

def choices (e : Pairing (Port V r)) (U : Finset V) (L B : ℕ) :=
  (singles e U B).filter fun d => L < (verts d).card

def family (e : Pairing (Port V r)) (U : Finset V) (L B j : ℕ) :=
  univ.filter fun c => Packing e c ∧ (pieces e c).card = j ∧
    pieces e c ⊆ choices e U L B

def bank (e : Pairing (Port V r)) (U : Finset V) (L B : ℕ) (x : ℝ) (j : ℕ) :=
  ∑ c ∈ family e U L B j, x ^ (verts c).card

theorem available (e : Pairing (Port V r)) (U : Finset V) (L B : ℕ)
    (x δ : ℝ) (hx : 0 ≤ x) (hs : ∀ i, loadAt e U B x i ≤ δ)
    (D : Finset V) :
    stock e U L B x - D.card * δ ≤
      ∑ d ∈ (choices e U L B).filter (fun d => Disjoint D (verts d)), x ^ (verts d).card := by
  let w := fun d : Port V r → Bool => x ^ (verts d).card
  let S := choices e U L B
  let hit := fun i => (singles e U B).filter (fun d => i ∈ verts d)
  have bad : (∑ d ∈ S.filter (fun d => ¬Disjoint D (verts d)), w d) ≤ D.card * δ := by
    refine (PortSpectrum.cover_sum _ D hit w (fun _ => pow_nonneg hx _) ?_).trans ?_
    · intro d hd
      obtain ⟨hs',hn⟩ := mem_filter.mp hd
      obtain ⟨i,hi,hd⟩ := not_disjoint_iff.mp hn
      exact ⟨i,hi,mem_filter.mpr ⟨(mem_filter.mp hs').1,hd⟩⟩
    · exact (sum_le_sum (fun i (_ : i ∈ D) => hs i)).trans (by rw [sum_const,nsmul_eq_mul])
  have h := sum_filter_add_sum_filter_not S (fun d => Disjoint D (verts d)) w
  change (∑ d ∈ S, w d) - _ ≤ ∑ d ∈ S.filter _, w d
  rw [← h]
  exact sub_le_iff_le_add.mpr (add_le_add le_rfl bad)

private theorem one_piece {e : Pairing (Port V r)} {d : Port V r → Bool}
    (hd : Single e d) : pieces e d = {d} := by
  ext u
  rw [pieces,mem_filter,mem_singleton]
  exact ⟨fun ⟨_,hu,h⟩ => hd.2.2 u hu.1 h hu.2.1, by
    rintro rfl; exact ⟨mem_univ _,hd,le_rfl⟩⟩

private theorem add_choice (e : Pairing (Port V r)) (U : Finset V) (L B j : ℕ)
    (c d : Port V r → Bool) (hc : c ∈ family e U L B j)
    (hd : d ∈ choices e U L B) (hs : Disjoint (verts c) (verts d)) :
    joinBits c d ∈ family e U L B (j+1) ∧ d ∈ pieces e (joinBits c d) ∧
    (verts (joinBits c d)).card = (verts c).card + (verts d).card := by
  obtain ⟨_,hp,hj,hc'⟩ := mem_filter.mp hc
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1
  obtain ⟨hu,he,hv⟩ := parts_union e c d hp hd'.1 hs
  have hn : d ∉ pieces e c := by
    intro h
    obtain ⟨⟨v,i⟩,hi⟩ := hd'.2.1
    have hci := Bool.le_iff_imp.mp ((mem_filter.mp h).2.2 (v,i)) hi
    exact (disjoint_left.mp hs) (a := v) (mem_filter.mpr ⟨mem_univ _,i,hci⟩)
      (mem_filter.mpr ⟨mem_univ _,i,hi⟩)
  rw [one_piece hd',union_comm,singleton_union] at he
  refine ⟨mem_filter.mpr ⟨mem_univ _,hu,?_,?_⟩,by rw [he]; simp,hv⟩
  · rw [he,card_insert_of_notMem hn,hj]
  · rw [he]
    exact insert_subset hd hc'

private theorem clear_bits {A : Type} (d c b : A → Bool)
    (hc : ∀ x, d x = true → c x = false)
    (hb : ∀ x, d x = true → b x = false)
    (he : (fun x => c x || d x) = fun x => b x || d x) : c = b := by
  funext x
  cases hd : d x with
  | false =>
    simpa [hd] using congrFun he x
  | true =>
    exact (hc x hd).trans (hb x hd).symm

private theorem fixed_choice (e : Pairing (Port V r)) (U : Finset V) (L B j : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (d : Port V r → Bool) (hd : d ∈ choices e U L B) :
    (∑ c ∈ family e U L B j, if Disjoint (verts c) (verts d)
      then x ^ (verts d).card * x ^ (verts c).card else 0) ≤
    ∑ a ∈ family e U L B (j+1), if d ∈ pieces e a then x ^ (verts a).card else 0 := by
  let S := (family e U L B j).filter fun c => Disjoint (verts c) (verts d)
  let f := fun c => joinBits c d
  let w := fun a : Port V r → Bool => x ^ (verts a).card
  have map (c) (hc : c ∈ S) := add_choice e U L B j c d (mem_filter.mp hc).1 hd
    (mem_filter.mp hc).2
  have off (c) (hc : c ∈ S) (p : Port V r) (hp : d p = true) : c p = false := by
    by_contra! h
    exact (disjoint_left.mp (mem_filter.mp hc).2) (a := p.1)
      (mem_filter.mpr ⟨mem_univ _,p.2,by simpa using h⟩)
      (mem_filter.mpr ⟨mem_univ _,p.2,hp⟩)
  have inj : Set.InjOn f ↑S := fun c hc b hb he => clear_bits d c b (off c hc) (off b hb) he
  rw [← sum_filter,← sum_filter]
  refine le_trans (b := ∑ a ∈ S.image f, w a) ?_ ?_
  · rw [sum_image inj]
    refine le_of_eq (sum_congr rfl ?_)
    intro c hc
    unfold w f
    rw [(map c hc).2.2,pow_add,mul_comm]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg hx _)
    intro a ha
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨(map c hc).1,(map c hc).2.1⟩

theorem grow (e : Pairing (Port V r)) (U : Finset V) (L B j : ℕ)
    (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hs : ∀ i, loadAt e U B x i ≤ δ) :
    (stock e U L B x - j * (B:ℝ) * δ) * bank e U L B x j ≤
      ((j:ℝ)+1) * bank e U L B x (j+1) := by
  let S := choices e U L B
  let w := fun c : Port V r → Bool => x ^ (verts c).card
  unfold bank
  rw [mul_sum,mul_sum]
  calc
    _ ≤ ∑ c ∈ family e U L B j, ∑ d ∈ S, if Disjoint (verts c) (verts d)
        then w d * w c else 0 := by
      apply sum_le_sum
      intro c hc
      obtain ⟨_,hp,hj,hs'⟩ := mem_filter.mp hc
      have size := cap_size e j B (c := c) ⟨hp,hj.le,fun d hd =>
        (mem_filter.mp (mem_filter.mp (hs' hd)).1).2.2.2⟩
      have hr : ((verts c).card : ℝ) ≤ j * (B:ℝ) := by exact_mod_cast size
      rw [← sum_filter,← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((sub_le_sub_left (mul_le_mul_of_nonneg_right hr hδ) _).trans
          (available e U L B x δ hx hs (verts c))) (pow_nonneg hx _)
    _ ≤ ∑ d ∈ S, ∑ a ∈ family e U L B (j+1), if d ∈ pieces e a
        then w a else 0 := by
      rw [sum_comm]
      exact sum_le_sum fun d hd => fixed_choice e U L B j x hx d hd
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      obtain ⟨_,_,hj,hsub⟩ := mem_filter.mp ha
      have eq : S.filter (fun d => d ∈ pieces e a) = pieces e a := by
        ext d
        rw [mem_filter]
        exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,hj,Nat.cast_succ]

end PortLink
