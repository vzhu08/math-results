import AstraLive.Walks

noncomputable section
open scoped Classical
open Finset
namespace PortSpectrum

variable {V P : Type} [Fintype V] [Fintype P]

def upto (P : Type) [Fintype P] (B : ℕ) := (range (B+1)).biUnion (words P)
def returning (v : P → V) (e : Equiv.Perm P) (B : ℕ) (i : V) :=
  (upto P B).filter (returnsAt v e i)
def simpleFrom (v : P → V) (e : Equiv.Perm P) (B : ℕ) (i : V) :=
  (returning v e B i).filter fun l => closed v e l ∧ (l.map v).Nodup
def weight (q : ℝ) (l : List P) := (q⁻¹)^l.length
def cycWeight (q : ℝ) (l : List P) := weight q l / (2 * l.length)
def circuits (v : P → V) (e : Equiv.Perm P) (B : ℕ) := (upto P B).filter (closed v e)

theorem cover_sum {A D : Type} (s : Finset A) (t : Finset D) (f : D → Finset A)
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (h : ∀ a ∈ s, ∃ d ∈ t, a ∈ f d) :
    (∑ a ∈ s, w a) ≤ ∑ d ∈ t, ∑ a ∈ f d, w a := by
  classical
  calc
    (∑ a ∈ s, w a) ≤ ∑ a ∈ s, ∑ d ∈ t, if a ∈ f d then w a else 0 := by
      refine Finset.sum_le_sum ?_
      intro a ha
      obtain ⟨d, hd, had⟩ := h a ha
      have hnonneg : ∀ i ∈ t, 0 ≤ (if a ∈ f i then w a else 0) := by
        intro i _
        split
        · exact hw a
        · exact le_rfl
      simpa only [ite_eq_left had] using Finset.single_le_sum hnonneg hd
    _ = ∑ d ∈ t, ∑ a ∈ s, if a ∈ f d then w a else 0 := Finset.sum_comm
    _ ≤ ∑ d ∈ t, ∑ a ∈ f d, w a := by
      refine Finset.sum_le_sum ?_
      intro d _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ _ => hw a)

theorem mem_upto (B : ℕ) (l : List P) : l ∈ upto P B ↔ l.length ≤ B := by
  simp only [upto,mem_biUnion,mem_range,mem_words]
  exact ⟨fun ⟨_,ht,h⟩ => by omega,fun h => ⟨_,Nat.lt_succ_of_le h,rfl⟩⟩

private theorem unique_root (v : P → V) (e : Equiv.Perm P) (B : ℕ) :
    (↑(univ : Finset V) : Set V).PairwiseDisjoint (returning v e B) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun l hi hj => ?_
  obtain ⟨_,y,_,hy,_,hyi⟩ := (mem_filter.mp hi).2.2
  obtain ⟨_,z,_,hz,_,hzj⟩ := (mem_filter.mp hj).2.2
  have he : y = z := Option.some.inj (hy.symm.trans hz)
  exact hij (hyi.symm.trans ((congrArg v he).trans hzj))

omit [Fintype P] in
private theorem wt_nonneg (q : ℝ) (hq : 3 ≤ q) (l : List P) : 0 ≤ weight q l :=
  pow_nonneg (inv_nonneg.mpr (by linarith)) _

theorem return_bound (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (hf : ∀ p, e p ≠ p) (B : ℕ) (q : ℝ) (hq : 3 ≤ q)
    (hd : ∀ i, ((univ.filter fun p => v p = i).card : ℝ) ≤ q+1) :
    (∑ i, ∑ w ∈ returning v e B i, weight q w) ≤
      2 * (∑ w ∈ circuits v e B, weight q w) := by
  let R := univ.biUnion (returning v e B)
  let bad := R.filter (fun l => ¬closed v e l)
  have hr : (∑ l ∈ R, weight q l) = (∑ i, ∑ w ∈ returning v e B i, weight q w) :=
    Finset.sum_biUnion (unique_root v e B)
  have hq0 : 0 < q := by linarith
  have hfib (i : V) : ((univ.filter fun p => v p = i).card : ℝ) * q⁻¹ ^ 2 ≤ 1/2 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [hd i]
  let shells (i : V) (u : List P) :=
    (univ.filter fun p => v p = i).image fun p => p :: (u ++ [e p])
  let rebuild (i : V) := (returning v e B i).biUnion (shells i)
  have hb : (∑ l ∈ bad, weight q l) ≤ (1/2) * ∑ l ∈ R, weight q l := by
    refine (cover_sum bad univ rebuild (weight q) (wt_nonneg q hq) ?_).trans ?_
    · intro l hl
      obtain ⟨hR,hn⟩ := mem_filter.mp hl
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hR
      obtain ⟨hb,h⟩ := mem_filter.mp hi
      obtain ⟨p,u,rfl,hu,_⟩ := strip v e he hf i l h hn
      have hul : u.length ≤ B := by
        rw [mem_upto,List.length_cons,List.length_append,List.length_singleton] at hb
        omega
      exact ⟨v p,mem_univ _,mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨(mem_upto _ _).mpr hul,hu⟩,
        mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩⟩⟩
    rw [hr,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (cover_sum (rebuild i) (returning v e B i) (shells i) (weight q)
      (wt_nonneg q hq) (fun _ hl => mem_biUnion.mp hl)).trans ?_
    rw [Finset.mul_sum]
    refine sum_le_sum fun u _ => ?_
    refine (sum_image_le_of_nonneg (fun l _ => wt_nonneg q hq l)).trans ?_
    have heq (p : P) : weight q (p :: (u ++ [e p])) = q⁻¹ ^ 2 * weight q u := by
      simp [weight,pow_succ]
      ring
    simp_rw [heq]
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfib i) (wt_nonneg q hq _)
  have hg : (∑ l ∈ R.filter (closed v e), weight q l) ≤
      ∑ l ∈ circuits v e B, weight q l := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ => wt_nonneg q hq l
    intro l h
    obtain ⟨hR,hc⟩ := mem_filter.mp h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hR
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hc⟩
  rw [← hr]
  have hsplit : (∑ l ∈ R.filter (closed v e), weight q l) + (∑ l ∈ bad, weight q l) =
      ∑ l ∈ R, weight q l := sum_filter_add_sum_filter_not _ _ _
  linarith

private def rotations (u w : List P) :=
  (range (u ++ w).length).image fun k => (u ++ w).rotate k

omit [Fintype P] in
private theorem cw_nonneg (q : ℝ) (hq : 3 ≤ q) (l : List P) : 0 ≤ cycWeight q l :=
  div_nonneg (wt_nonneg q hq _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

omit [Fintype P] in
private theorem rotate_cost (u w : List P) (q : ℝ) (hq : 3 ≤ q) :
    (∑ l ∈ rotations u w, cycWeight q l) ≤ weight q u / 2 * weight q w := by
  unfold rotations
  refine (sum_image_le_of_nonneg (fun l _ => cw_nonneg q hq l)).trans ?_
  have hw (k) : cycWeight q ((u ++ w).rotate k) =
      weight q u * weight q w / (2 * (u ++ w).length) := by
    simp only [cycWeight,weight,List.length_rotate,List.length_append,pow_add]
  simp_rw [hw]
  rw [sum_const,card_range,nsmul_eq_mul]
  by_cases h : (u ++ w).length = 0
  · rw [h,Nat.cast_zero,zero_mul]
    exact mul_nonneg (div_nonneg (wt_nonneg q hq _) (by norm_num)) (wt_nonneg q hq _)
  · apply le_of_eq
    have hn : (↑(u ++ w).length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    field_simp

theorem nonsimple (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (hf : ∀ p, e p ≠ p) (B : ℕ) (q : ℝ) (hq : 3 ≤ q)
    (hd : ∀ i, ((univ.filter fun p => v p = i).card : ℝ) ≤ q+1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hs : ∀ i, (∑ u ∈ simpleFrom v e B i, weight q u) ≤ 2 * δ) :
    (∑ l ∈ (circuits v e B).filter (fun l => ¬(l.map v).Nodup), cycWeight q l) ≤
      4 * δ * B * (∑ l ∈ circuits v e B, cycWeight q l) := by
  let F (i : V) := (simpleFrom v e B i).biUnion fun u =>
    (returning v e B i).biUnion (rotations u)
  have total : (∑ w ∈ circuits v e B, weight q w) ≤
      2 * B * (∑ w ∈ circuits v e B, cycWeight q w) := by
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    obtain ⟨h,hc⟩ := mem_filter.mp hw
    have hlen : (w.length : ℝ) ≤ B := Nat.cast_le.mpr ((mem_upto _ _).mp h)
    have hpos : 0 < (w.length : ℝ) := by
      apply Nat.cast_pos.mpr
      cases w with
      | nil => exact False.elim hc
      | cons => simp
    exact le_trans (le_of_eq (mul_div_cancel₀ (weight q w)
      (show (2 : ℝ) * w.length ≠ 0 by positivity)).symm)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen (by norm_num))
        (cw_nonneg q hq w))
  have per (i : V) : (∑ l ∈ F i, cycWeight q l) ≤
      δ * ∑ w ∈ returning v e B i, weight q w := by
    refine (cover_sum (F i) (simpleFrom v e B i)
      (fun u => (returning v e B i).biUnion (rotations u)) (cycWeight q)
      (cw_nonneg q hq) (fun _ hl => mem_biUnion.mp hl)).trans ?_
    have hi : (∑ u ∈ simpleFrom v e B i, weight q u / 2) ≤ δ := by
      rw [show (∑ u ∈ simpleFrom v e B i, weight q u / 2) =
          (∑ u ∈ simpleFrom v e B i, weight q u) * 2⁻¹ by
            simp only [div_eq_mul_inv,sum_mul]]
      linarith [hs i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (sum_nonneg fun _ _ => wt_nonneg q hq _))
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    refine (cover_sum _ (returning v e B i) (rotations u) (cycWeight q)
      (cw_nonneg q hq) (fun _ hl => mem_biUnion.mp hl)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun w _ => rotate_cost u w q hq
  refine (cover_sum _ univ F (cycWeight q) (cw_nonneg q hq) ?_).trans
    ((sum_le_sum fun i _ => per i).trans ?_)
  · intro l hl
    obtain ⟨hC,hn⟩ := mem_filter.mp hl
    obtain ⟨hlen,hc⟩ := mem_filter.mp hC
    obtain ⟨i,u,w,k,hk,heq,hu,hcu,hdu,hw⟩ := split_walk v e he hf l hc hn
    have hlen' : u.length + w.length = l.length := by
      rw [← heq,List.length_rotate,List.length_append]
    rw [mem_upto] at hlen
    exact ⟨i,mem_univ i,mem_biUnion.mpr ⟨u,mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_upto _ _).mpr (by omega),hu⟩,hcu,hdu⟩,
      mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨(mem_upto _ _).mpr (by omega),hw⟩,
        mem_image.mpr ⟨k,mem_range.mpr (by rw [List.length_append,hlen']; exact hk),heq⟩⟩⟩⟩
  · rw [← mul_sum]
    have h := return_bound v e he hf B q hq hd
    linarith only [mul_le_mul_of_nonneg_left h hδ, mul_le_mul_of_nonneg_left total hδ]

end PortSpectrum
