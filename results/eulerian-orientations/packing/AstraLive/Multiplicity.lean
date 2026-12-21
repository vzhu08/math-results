import AstraLive.Link
import AstraLive.Loss

noncomputable section
open scoped Classical
open CircuitPorts PortSpectrum Finset
namespace PortLink
variable {V P : Type} [Fintype V] [Fintype P] {r : ℕ}

def singles (e : Pairing (Port V r)) (U : Finset V) (B : ℕ) :=
  univ.filter fun c => Single e c ∧ verts c ⊆ U ∧ (verts c).card ≤ B

def stock (e : Pairing (Port V r)) (U : Finset V) (L B : ℕ) (z : ℝ) :=
  ∑ c ∈ (singles e U B).filter (fun c => L < (verts c).card), z ^ (verts c).card

def loadAt (e : Pairing (Port V r)) (U : Finset V) (B : ℕ) (z : ℝ) (i : V) :=
  ∑ c ∈ (singles e U B).filter (fun c => i ∈ verts c), z ^ (verts c).card

def active (c : Port V r → Bool) (D : Finset V) :=
  univ.filter fun p => p.1 ∈ D ∧ c p = true

theorem active_card (e : Pairing (Port V r)) (c : Port V r → Bool)
    (hc : Packing e c) (D : Finset V) :
    (active c D).card = 2 * (verts c ∩ D).card := by
  classical
  let F (v : V) := (active c D).filter fun p => p.1 = v
  have cover : active c D = (verts c ∩ D).biUnion F := by
    apply Finset.ext
    rintro ⟨v, i⟩
    rw [Finset.mem_biUnion]
    constructor
    · intro hp
      obtain ⟨hv, hi⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨v, Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi⟩, hv⟩,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    · rintro ⟨w, _, hp⟩
      exact (Finset.mem_filter.mp hp).1
  calc
    (active c D).card = ((verts c ∩ D).biUnion F).card :=
      congrArg Finset.card cover
    _ = ∑ v ∈ verts c ∩ D, (F v).card := by
      apply Finset.card_biUnion
      intro v _ w _ hvw
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have hpv : p.1 = v := (Finset.mem_filter.mp hp).2
      have hpw : p.1 = w := (Finset.mem_filter.mp hq).2
      exact hvw (hpv.symm.trans hpw)
    _ = ∑ _v ∈ verts c ∩ D, (2 : ℕ) := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      obtain ⟨hv', hd⟩ := Finset.mem_inter.mp hv
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hv').2
      rcases hc.2 v with hzero | ⟨i, j, hij, hslots⟩
      · have hfalse : c (v, k) = false := hzero k
        simp [hfalse] at hk
      · change ∀ l, c (v,l) = true ↔ l = i ∨ l = j at hslots
        have hF : F v = {(v, i), (v, j)} := by
          apply Finset.ext
          rintro ⟨w, l⟩
          by_cases hw : w = v
          · subst w
            simp [F, active, hd, hslots]
          · simp [F, active, hw]
        rw [hF]
        exact Finset.card_pair (by simp [hij])
    _ = 2 * (verts c ∩ D).card := by
      simp [Finset.sum_const, Nat.mul_comm]

omit [Fintype P] in
theorem word_bound (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (S : Finset (List P)) (T : Finset (Port V r → Bool)) (D : Finset V)
    (h : ∀ l ∈ S, closed (site f) g l ∧ (l.map (site f)).Nodup ∧
      color e f l ∈ T ∧ ∃ p, l.getLast? = some p ∧ site f p ∈ D)
    (W : ℕ → ℝ) (hw : ∀ k, 0 ≤ W k) :
    ∑ l ∈ S, W l.length ≤ ∑ c ∈ T, 2 * ((verts c ∩ D).card : ℝ) * W (verts c).card := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := color e f) (fun l hl => (h l hl).2.2.1)]
  apply sum_le_sum
  intro c _
  let F := S.filter (fun l => color e f l = c)
  have prop (l) (hl : l ∈ F) :
      closed (site f) g l ∧ (l.map (site f)).Nodup ∧ color e f l = c ∧
        ∃ p, l.getLast? = some p ∧ site f p ∈ D := by
    obtain ⟨hs,hc⟩ := mem_filter.mp hl
    exact ⟨(h l hs).1,(h l hs).2.1,hc,(h l hs).2.2.2⟩
  have bound : F.card ≤ 2 * (verts c ∩ D).card := by
    rcases F.eq_empty_or_nonempty with h0 | ⟨l,hl⟩
    · simp [h0]
    obtain ⟨h₁,h₂,h₃,p,_,_⟩ := prop l hl
    have cp : Packing e c := h₃ ▸ (word_single e f g hg l h₁ h₂).1.1
    rw [← active_card e c cp]
    apply card_le_card_of_injOn (fun t => f (t.getLast?.getD p))
    · intro t ht
      obtain ⟨_,_,he,y,hy,hd⟩ := prop t ht
      have ha := List.mem_of_getLast? hy
      change f (t.getLast?.getD p) ∈ active c D
      rw [hy,Option.getD_some,← he]
      exact mem_filter.mpr ⟨mem_univ _,hd,(used _ _ _ _).mpr ⟨y,ha,Or.inl rfl⟩⟩
    · intro t ht u hu htu
      obtain ⟨ct,nt,et,y,hy,_⟩ := prop t ht
      obtain ⟨cu,nu,eu,z,hz,_⟩ := prop u hu
      apply word_unique e f g hg t u ct nt cu nu (et.trans eu.symm)
      rw [hy,hz]
      simp only [hy,hz,Option.getD_some] at htu
      exact congrArg some (f.injective htu)
  calc
    _ = ∑ _l ∈ F, W (verts c).card := by
      apply sum_congr rfl
      intro l hl
      obtain ⟨h₁,h₂,h₃,_⟩ := prop l hl
      rw [← h₃,(word_single e f g hg l h₁ h₂).2.2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (hw _)

private theorem mem_singles (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (U : Finset V) (hf : ∀ p, site f p ∈ U) (B : ℕ)
    (l : List P) (hl : l ∈ upto P B) (hc : closed (site f) g l)
    (hn : (l.map (site f)).Nodup) : color e f l ∈ singles e U B := by
  obtain ⟨hs,he,ht⟩ := word_single e f g hg l hc hn
  apply mem_filter.mpr
  refine ⟨mem_univ _,hs,?_,by rw [ht]; exact (mem_upto _ _).mp hl⟩
  rw [he]
  intro i hi
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact hf p

private theorem simple_bound (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (U : Finset V) (hf : ∀ p, site f p ∈ U) (L B : ℕ)
    (q : ℝ) (hq : 0 < q) (z : ℝ) (hz : 0 ≤ z) :
    (∑ l ∈ ((circuits (site f) g B).filter (fun l => L < l.length)).filter
      (fun l => (l.map (site f)).Nodup), cycWeight q l * z^l.length) ≤
      stock e U L B (q⁻¹ * z) := by
  let W := fun k : ℕ => (q⁻¹)^k / (2*k) * z^k
  refine (word_bound e f g hg _ ((singles e U B).filter
    (fun c => L < (verts c).card)) univ ?_ W (by intro k; unfold W; positivity)).trans ?_
  · intro l hl
    obtain ⟨h,hn⟩ := mem_filter.mp hl
    obtain ⟨h,hL⟩ := mem_filter.mp h
    obtain ⟨hu,hc⟩ := mem_filter.mp h
    obtain ⟨p,_,hp,_⟩ := seam (site f) g l hc
    refine ⟨hc,hn,mem_filter.mpr ⟨mem_singles e f g hg U hf B l hu hc hn,?_⟩,
      p,hp,mem_univ _⟩
    rwa [(word_single e f g hg l hc hn).2.2]
  · refine le_of_eq (sum_congr rfl ?_)
    intro c hc
    have hp : 0 < ((verts c).card : ℝ) := by
      exact_mod_cast (Nat.zero_le L).trans_lt (mem_filter.mp hc).2
    rw [inter_univ,mul_pow]
    unfold W
    field_simp

theorem walk_gain (e : Pairing (Port V r)) (f : P ↪ Port V r)
    (g : Equiv.Perm P) (hg : ∀ p, f (g p) = e.mate (f p))
    (U : Finset V) (hf : ∀ p, site f p ∈ U) (L B : ℕ)
    (q : ℝ) (hq : 3 ≤ q) (hd : (2 : ℝ)*r ≤ q+1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hB : 8 * δ * B ≤ 1)
    (hs : ∀ i, loadAt e U B q⁻¹ i ≤ δ)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ l ∈ (circuits (site f) g B).filter (fun l => L < l.length),
      cycWeight q l * z^l.length) ≤
        stock e U L B (q⁻¹ * z) + 8 * δ * B * stock e U 0 B q⁻¹ := by
  have hi : Function.Involutive g := fun p => f.injective (by rw [hg,hg,e.inv])
  have hfree : ∀ p, g p ≠ p := fun p hp => e.free (f p) ((hg p).symm.trans (congrArg f hp))
  have hdeg (i : V) : ((univ.filter fun p => site f p = i).card : ℝ) ≤ q+1 := by
    refine le_trans ?_ hd
    have h := card_le_card_of_injOn (s := univ.filter fun p => site f p = i)
      (t := (univ : Finset (Slot r))) (fun p => (f p).2) (fun _ _ => mem_univ _)
      (fun p hp y hy he => f.injective (Prod.ext
        ((mem_filter.mp hp).2.trans (mem_filter.mp hy).2.symm) he))
    simp [Slot] at h
    exact_mod_cast h
  have hq' : 0 < q := by linarith
  have root (i : V) : (∑ l ∈ simpleFrom (site f) g B i, weight q l) ≤ 2 * δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs i) (by norm_num : (0:ℝ) ≤ 2))
    refine (word_bound e f g hg _ ((singles e U B).filter (fun c => i ∈ verts c))
      {i} ?_ (fun k => (q⁻¹)^k) (fun _ => by positivity)).trans ?_
    · intro l hl
      obtain ⟨h,hc,hn⟩ := mem_filter.mp hl
      obtain ⟨hu,_,_,p,_,hp,_,hi⟩ := mem_filter.mp h
      refine ⟨hc,hn,mem_filter.mpr ⟨mem_singles e f g hg U hf B l hu hc hn,?_⟩,
        p,hp,mem_singleton.mpr hi⟩
      rw [(word_single e f g hg l hc hn).2.1]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,List.mem_of_getLast? hp,hi⟩)
    · unfold loadAt
      rw [mul_sum]
      apply sum_le_sum
      intro c hc
      have ha : verts c ∩ {i} = {i} := inter_eq_right.mpr (singleton_subset_iff.mpr
        (mem_filter.mp hc).2)
      simp [ha]
  let C := circuits (site f) g B
  let ok := fun l : List P => (l.map (site f)).Nodup
  have bad := nonsimple _ _ hi hfree B q hq hdeg δ hδ root
  have good := simple_bound e f g hg U hf 0 B q hq' 1 (by norm_num)
  have hn : C.filter (fun l => 0 < l.length) = C := by
    apply filter_true_of_mem
    rintro (_|⟨p,l⟩) h
    · exact False.elim (mem_filter.mp h).2
    · simp
  change (∑ l ∈ (C.filter (fun l => 0 < l.length)).filter ok,
    cycWeight q l * (1:ℝ)^l.length) ≤ _ at good
  simp only [hn,one_pow,mul_one] at good
  have cw (l : List P) : 0 ≤ cycWeight q l := by unfold cycWeight weight; positivity
  have W : ∑ l ∈ C, cycWeight q l ≤ 2 * stock e U 0 B q⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right hB (sum_nonneg (s := C) (fun l _ => cw l))
    have split := sum_filter_add_sum_filter_not C ok (cycWeight q)
    change (∑ l ∈ C.filter (fun l => ¬ok l), cycWeight q l) ≤
      4 * δ * B * ∑ l ∈ C, cycWeight q l at bad
    linarith
  rw [← sum_filter_add_sum_filter_not _ ok]
  refine add_le_add (simple_bound e f g hg U hf L B q hq' z hz) ?_
  refine le_trans ?_ (bad.trans ?_)
  · refine le_trans (sum_le_sum (g := cycWeight q) ?_) ?_
    · exact fun l _ => mul_le_of_le_one_right (cw l) (pow_le_one₀ hz hz')
    · apply sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => cw l)
      intro l hl
      obtain ⟨h,h'⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,h'⟩
  · exact (mul_le_mul_of_nonneg_left W (by positivity : 0 ≤ 4 * δ * B)).trans
      (by apply le_of_eq; ring)

end PortLink
