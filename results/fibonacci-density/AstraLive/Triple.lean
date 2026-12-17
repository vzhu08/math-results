import AstraLive.Fibers

namespace FibSums.Gap

open Finset Lacunary Charge
open scoped Classical
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ} {I : Tag} {B : Values}

def indices (p : Scale q) (u : ℕ → ℝ) (I : Tag) (b : ℝ) :=
  I.filter fun i => p.c*u i ≤ |b| ∧ |b| ≤ 2*u i

def residual (p : Scale q) (u : ℕ → ℝ) (I : Tag) (b : ℝ) :=
  (indices p u I b).biUnion fun t =>
    insert (u t - b)
      ((((I ×ˢ I).filter (fun e => dif u e = b - u t)).image fun e => u e.1 - b) ∪
        ((inputs u I (b + u t)).image fun e => u e.1 - b))

theorem residual_size (p : Scale q) (hu : Growth u q) (I : Tag) {b : ℝ} (hb : b ∉ I.image u) :
    (residual p u I b).card ≤ p.L*(1+p.L+2*p.L) := by
  have hi : (indices p u I b).card ≤ p.L := window p hu _ _ (fun _ h => (mem_filter.mp h).2)
  apply card_biUnion_le.trans
  apply le_trans _ (Nat.mul_le_mul_right (1+p.L+2*p.L) hi)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  have hne : b - u t ≠ 0 := sub_ne_zero.mpr (fun e =>
    hb (mem_image.mpr ⟨t,(mem_filter.mp ht).1,e.symm⟩))
  have h₁ := multiplicity p hu (b-u t) hne
    ((I ×ˢ I).filter fun e => dif u e = b-u t) (fun _ h => (mem_filter.mp h).2)
  have h₂ := all_sums p hu I (b+u t)
  apply (card_insert_le _ _).trans
  have hl := Nat.add_le_add (card_image_le (f := fun e : ℕ × ℕ => u e.1-b) |>.trans h₁)
    (card_image_le (f := fun e : ℕ × ℕ => u e.1-b) |>.trans h₂)
  exact (Nat.add_le_add_right ((card_union_le _ _).trans hl) 1).trans_eq (by omega)

private theorem neg_top (p : Scale q) (hu : Growth u q) {i j k : ℕ} {b : ℝ}
    (he : b = u i + u k - u j) (h₁ : i+(p.K+1) ≤ j) (h₂ : k < j) :
    p.c*u j ≤ |b| ∧ |b| ≤ 2*u j := by
  have hq : 0 < q := by linarith [p.growth]
  have hl := (hu i).2.trans (separate p hu (show i+1+p.K ≤ j by omega))
  have hk := single p hu h₂
  have e := congrArg (· * u j) p.margin
  have hn : p.c*u j ≤ -b := by
    apply le_of_mul_le_mul_left _ hq
    rw [he]
    nlinarith
  have hf := (mul_pos p.pos (hu j).1).trans_le hn
  rw [abs_of_neg (by linarith : b < 0)]
  exact ⟨hn,by linarith [(hu i).1,(hu k).1,(hu j).1]⟩

private theorem pos_top (p : Scale q) (hu : Growth u q) {i j k : ℕ} {b : ℝ}
    (he : b = u i + u k - u j) (h₁ : j < i) (h₂ : k ≤ i) :
    p.c*u i ≤ |b| ∧ |b| ≤ 2*u i := by
  have h₃ := low p hu h₁
  have h₄ := (monotone p hu).monotone h₂
  have hb := (monotone p hu) h₁
  rw [abs_of_pos (by linarith [(hu k).1] : 0 < b)]
  constructor <;> linarith [(hu k).1,(hu j).1]

private theorem locate (p : Scale q) (hu : Growth u q) {i j k : ℕ} {b : ℝ}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hb : b ∉ I.image u)
    (he : b = u i + u k - u j) :
    u i - b ∈ residual p u I b ∪ (nearPairs I (p.K+1)).image (dif u) := by
  have hij : j ≠ i := by
    rintro rfl
    exact hb (mem_image.mpr ⟨k,hk,by linarith⟩)
  have hkj : j ≠ k := by
    rintro rfl
    exact hb (mem_image.mpr ⟨i,hi,by linarith⟩)
  have left (h : i ∈ indices p u I b) : u i-b ∈ residual p u I b :=
    mem_biUnion.mpr ⟨i,h,mem_insert_self _ _⟩
  have mid (h : k ∈ indices p u I b) : u i-b ∈ residual p u I b := by
    apply mem_biUnion.mpr
    refine ⟨k,h,mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(i,j),?_,rfl⟩))⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,by dsimp [dif]; linarith⟩
  have right (h : j ∈ indices p u I b) : u i-b ∈ residual p u I b := by
    apply mem_biUnion.mpr
    refine ⟨j,h,mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(i,k),?_,rfl⟩))⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hk⟩,by dsimp; linarith⟩
  by_cases h : i < j ∧ k < j
  · by_cases h' : k + (p.K+1) ≤ j
    · exact mem_union_left _ (right (mem_filter.mpr ⟨hj,neg_top p hu
        (show b = u k + u i - u j by linarith) h' h.1⟩))
    exact mem_union_right _ (mem_image.mpr ⟨(j,k),
      mem_filter.mpr ⟨mem_product.mpr ⟨hj,hk⟩,by dsimp; omega⟩,by dsimp [dif]; linarith⟩)
  apply mem_union_left
  rcases le_total k i with h'|h'
  · exact left (mem_filter.mpr ⟨hi,pos_top p hu he (by omega) h'⟩)
  exact mid (mem_filter.mpr ⟨hk,pos_top p hu (show b = u k + u i - u j by linarith)
    (by omega) h'⟩)

theorem overlap_small (p : Scale q) (hu : Growth u q) (I : Tag) (B : Values)
    (hd : Disjoint (I.image u) B) :
    (diff (I.image u) B ∩ diff (I.image u) (I.image u)).card ≤
      B.card * (p.L*(1+p.L+2*p.L)) + 2*(p.K+1)*I.card := by
  let R := B.biUnion (residual p u I)
  let A := (nearPairs I (p.K+1)).image (dif u)
  have sub : diff (I.image u) B ∩ diff (I.image u) (I.image u) ⊆ R ∪ A := by
    intro v hv
    obtain ⟨hm,hn⟩ := mem_inter.mp hv
    obtain ⟨⟨a,b⟩,h₁,e₁⟩ := mem_image.mp hm
    obtain ⟨⟨z,w⟩,h₂,e₂⟩ := mem_image.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp h₁
    obtain ⟨hz,hw⟩ := mem_product.mp h₂
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
    change u i - b = v at e₁
    change u j - u k = v at e₂
    rw [← e₁]
    rcases mem_union.mp (locate p hu hi hj hk (disjoint_left.mp hd.symm hb)
      (by linarith)) with hx|hx
    · exact mem_union_left _ (mem_biUnion.mpr ⟨b,hb,hx⟩)
    exact mem_union_right _ hx
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  refine Nat.add_le_add ?_ (card_image_le.trans (near_count _ _))
  apply card_biUnion_le.trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun b hb => residual_size p hu I (disjoint_left.mp hd.symm hb)

end
end FibSums.Gap
