import AstraLive.Scale

namespace FibSums.Lacunary

open Finset
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

private theorem opposite (p : Scale q) (h : Growth u q) {j : ℕ} {B : Finset ℕ}
    (hf : Far p.K B) (hl : ∀ i ∈ B, i < j) :
    ∑ i ∈ B, u i ≤ (1-p.c)*u j := by
  have hc : 0 < 1-p.c := by
    have hq := p.growth
    have hp := p.small
    nlinarith [p.margin]
  rcases B.eq_empty_or_nonempty with rfl|hb
  · rw [sum_empty]; exact mul_nonneg hc.le (h j).1.le
  let m := B.max' hb
  have hm : m ∈ B := max'_mem B hb
  have hb' : (B.erase m).card ≤ 1 := by
    rw [card_erase_of_mem hm]
    have := hf.1
    omega
  have small : ∑ i ∈ B.erase m, u i ≤ p.d*u m := by
    rcases (B.erase m).eq_empty_or_nonempty with he|he
    · rw [he,sum_empty]; exact mul_nonneg p.small.le (h m).1.le
    obtain ⟨i,hi⟩ := card_eq_one.mp (le_antisymm hb' (card_pos.mpr he))
    have hmem : i ∈ B.erase m := by rw [hi]; simp
    obtain ⟨hne,hb''⟩ := mem_erase.mp hmem
    rw [hi,sum_singleton]
    exact separate p h (hf.2 i hb'' m hm (lt_of_le_of_ne (le_max' _ _ hb'') hne))
  calc
    _ = (∑ i ∈ B.erase m, u i) + u m := (sum_erase_add _ _ hm).symm
    _ ≤ (1+p.d)*u m := by linarith
    _ = (1-p.c)*(q*u m) := by rw [← mul_assoc,p.margin]
    _ ≤ _ := mul_le_mul_of_nonneg_left (single p h (hl m hm)) hc.le

theorem dominates (p : Scale q) (h : Growth u q) {A B : Finset ℕ} {j : ℕ}
    (ha : Far p.K A) (hb : Far p.K B) (hd : Disjoint A B)
    (hj : j ∈ A) (hl : ∀ i ∈ A ∪ B, i ≤ j) :
    p.c * u j ≤ (∑ i ∈ A, u i) - ∑ i ∈ B, u i ∧
    (∑ i ∈ A, u i) - ∑ i ∈ B, u i ≤ 2*u j := by
  have opp := opposite p h (j := j) hb (fun i hi =>
    lt_of_le_of_ne (hl i (mem_union_right _ hi))
      (fun he => disjoint_left.mp hd hj (he ▸ hi)))
  have low : u j ≤ ∑ i ∈ A, u i := single_le_sum (f := u) (fun i _ => (h i).1.le) hj
  have high : ∑ i ∈ A, u i ≤ 2 * u j := by
    calc
      _ ≤ ∑ _ ∈ A, u j := sum_le_sum fun i hi =>
        (monotone p h).monotone (hl i (mem_union_left _ hi))
      _ = (A.card : ℝ) * u j := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ha.1) (h j).1.le
  have pos : 0 ≤ ∑ i ∈ B, u i := sum_nonneg fun i _ => (h i).1.le
  constructor <;> linarith

def peak (r : Rep) := (r.1 ∪ r.2).sup id

theorem leading (p : Scale q) (h : Growth u q) {v : ℝ} {r : Rep}
    (hs : Signed u p.K v r) (hn : 0 < r.1.card + r.2.card) (hv : 0 ≤ v) :
    peak r ∈ r.1 ∧ p.c * u (peak r) ≤ v ∧ v ≤ 2*u (peak r) := by
  obtain ⟨ha,hb,hd,he⟩ := hs
  have hp : (r.1 ∪ r.2).Nonempty := by
    rwa [← card_pos,card_union_of_disjoint hd]
  have hpeak : peak r = (r.1 ∪ r.2).max' hp := by
    exact le_antisymm (Finset.sup_le (fun i hi => le_max' _ i hi))
      (le_sup (f := id) (max'_mem _ hp))
  have hm : peak r ∈ r.1 ∪ r.2 := by rw [hpeak]; exact max'_mem _ _
  have hl : ∀ i ∈ r.1 ∪ r.2, i ≤ peak r := fun i hi => le_sup (f := id) hi
  rcases mem_union.mp hm with hx|hx
  · exact ⟨hx,he ▸ dominates p h ha hb hd hx hl⟩
  have ll := (dominates p h hb ha hd.symm hx (by rw [union_comm]; exact hl)).1
  have pos := mul_pos p.pos (h (peak r)).1
  linarith

end
end FibSums.Lacunary
