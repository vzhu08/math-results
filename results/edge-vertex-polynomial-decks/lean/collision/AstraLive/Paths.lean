import AstraLive.SparseBase

open Finset
noncomputable section
namespace GraphPolynomial
open Peel

namespace PathAux

variable {n : ℕ} {A : Mat n} {e : Pair n} {x y : Fin n} {k : ℕ}
  {S : Finset (Fin n)}

lemma pow_nonnegative (ha : Simple A) (k : ℕ) (x y : Fin n) :
    0 ≤ (A ^ k) x y := by
  induction k generalizing x with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply sum_nonneg
    intro z _
    rcases ha.2.2 x z with h|h <;> simp [h, ih z]

lemma step_iff (ha : Simple A) : 0 < (A ^ (k+1)) x y ↔
    ∃ z, A x z = 1 ∧ 0 < (A ^ k) z y := by
  rw [pow_succ', Matrix.mul_apply]
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply sum_nonpos
    intro z _
    rcases ha.2.2 x z with h'|h'
    · simp [h']
    simpa [h'] using hn z h'
  rintro ⟨z,hxz,hz⟩
  apply sum_pos' _ ⟨z,mem_univ _,by simpa [hxz] using hz⟩
  intro i _
  rcases ha.2.2 x i with hi|hi <;> simp [hi, pow_nonnegative ha]

/-- The vertices of a shortest walk are distinct. An interior vertex has two
neighbors in this set, and either endpoint contributes a deficit of at most one. -/
lemma shortest_set (ha : Simple A) (h : 0 < (A ^ k) x y)
    (hmin : ∀ j < k, ¬ 0 < (A ^ j) x y) :
    ∃ S : Finset (Fin n), x ∈ S ∧ y ∈ S ∧ S.card = k + 1 ∧
      (∀ i ∈ S, ∃ j ≤ k, 0 < (A ^ j) i y) ∧
      (∀ i ∈ S, 2 ≤ (nbr A S i).card + (if i = x then 1 else 0) +
        (if i = y then 1 else 0)) := by
  induction k generalizing x with
  | zero =>
    have he : x = y := by
      by_contra hn
      simp [hn] at h
    subst x
    refine ⟨{y}, by simp, by simp, by simp, ?_, ?_⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨0, le_rfl, h⟩
    intro i hi
    obtain rfl := mem_singleton.mp hi
    simp only [ite_true]
    omega
  | succ k ih =>
    obtain ⟨z,hxz,hz⟩ := (step_iff ha).mp h
    have hmin' : ∀ j < k, ¬ 0 < (A ^ j) z y := by
      intro j hj hp
      exact hmin (j+1) (Nat.succ_lt_succ hj) ((step_iff ha).mpr ⟨z,hxz,hp⟩)
    obtain ⟨T,hzT,hyT,ht,hr,hd⟩ := ih hz hmin'
    have hf : x ∉ T := by
      intro hx
      obtain ⟨j,hj,hp⟩ := hr x hx
      exact hmin j (Nat.lt_succ_of_le hj) hp
    refine ⟨insert x T, mem_insert_self _ _, mem_insert_of_mem hyT,
      by rw [card_insert_of_notMem hf, ht], ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨k+1, le_rfl, h⟩
      obtain ⟨j,hj,hp⟩ := hr _ hi
      exact ⟨j, Nat.le_succ_of_le hj, hp⟩
    intro i hi
    have hz' : z ∈ nbr A (insert x T) x :=
      mem_filter.mpr ⟨mem_insert_of_mem hzT, hxz⟩
    rcases mem_insert.mp hi with rfl|hi
    · have hp := card_pos.mpr (show (nbr A (insert i T) i).Nonempty from ⟨z,hz'⟩)
      simp only [ite_true]
      omega
    have hdi := hd i hi
    have hi' : i ≠ x := fun he => hf (he ▸ hi)
    simp only [hi', ite_false, add_zero]
    by_cases he : i = z
    · subst i
      have hl := CycleAux.loss ha (mem_insert_self x T) (mem_insert_of_mem hzT)
      rw [erase_insert hf, ite_eq_left hz'] at hl
      simp only [ite_true] at hdi
      omega
    have hl := card_le_card (nbr_mono (A := A) (subset_insert x T) i)
    simp only [he, ite_false, add_zero] at hdi
    omega

lemma restore_degree (ha : Simple A) (he : e ∈ edges A) (hx : e.1 ∈ S) (hy : e.2 ∈ S)
    (i : Fin n) : (nbr (del A e) S i).card + (if i = e.1 then 1 else 0) +
      (if i = e.2 then 1 else 0) = (nbr A S i).card := by
  obtain ⟨hlt,hxy⟩ := edge_iff.mp he
  by_cases hu : i = e.1
  · subst i
    have h : nbr (del A e) S e.1 = (nbr A S e.1).erase e.2 := by
      ext j
      by_cases hj : j = e.2 <;> simp [nbr, del, hj, hlt.ne]
    have hm : e.2 ∈ nbr A S e.1 := mem_filter.mpr ⟨hy,hxy⟩
    simp only [h, hlt.ne, ite_true, ite_false, add_zero]
    exact card_erase_add_one hm
  by_cases hv : i = e.2
  · subst i
    have h : nbr (del A e) S e.2 = (nbr A S e.2).erase e.1 := by
      ext j
      by_cases hj : j = e.1 <;> simp [nbr, del, hj, hlt.ne']
    have hm : e.1 ∈ nbr A S e.2 := mem_filter.mpr ⟨hx,(ha.2.1 _ _).trans hxy⟩
    simp only [h, hlt.ne', ite_true, ite_false, add_zero]
    exact card_erase_add_one hm
  have h : nbr (del A e) S i = nbr A S i := by
    ext j
    simp [nbr, del, hu, hv]
  simp [h,hu,hv]

/-- Close a shortest alternate path with its missing edge. -/
lemma cycle_set (ha : Simple A) (h : alternate A k)
    (hmin : ∀ j < k, ¬ alternate A j) :
    ∃ S : Finset (Fin n), S.card = k + 1 ∧ S.card ≤ (within A S).card ∧
      ∀ i ∈ S, 2 ≤ (nbr A S i).card := by
  obtain ⟨e,he,hp⟩ := h
  obtain ⟨T,hx,hy,ht,_,hd⟩ := shortest_set (CycleAux.del_simple ha e) hp
    (fun j hj h' => hmin j hj ⟨e,he,h'⟩)
  have hd' (i) (hi : i ∈ T) : 2 ≤ (nbr A T i).card := by
    rw [← restore_degree ha he hx hy i]
    exact hd i hi
  refine ⟨T, ht, ?_, hd'⟩
  have hsum : (∑ _i ∈ T, 2 : ℕ) ≤ ∑ i ∈ T, (nbr A T i).card := sum_le_sum hd'
  rw [sum_const, smul_eq_mul, handshake ha] at hsum
  omega

lemma active_cross (ha : Simple A) (hs : ¬ Split A) (hw : (within A S).Nonempty)
    (ht : ¬ active A ⊆ S) :
    ∃ i ∈ S, ∃ j ∉ S, A i j = 1 := by
  by_contra! hn
  have hcut (e : Pair n) (he : e ∈ edges A) : ends e ⊆ S ∨ ends e ⊆ Sᶜ := by
    rw [ends_sub, ends_sub, mem_compl, mem_compl]
    have h₁ := (edge_iff.mp he).2
    have h₂ := (ha.2.1 e.2 e.1).trans h₁
    by_cases hi : e.1 ∈ S
    · exact Or.inl ⟨hi, by_contra fun hj => hn _ hi _ hj h₁⟩
    exact Or.inr ⟨hi, fun hj => hn _ hj _ hi h₂⟩
  apply ht
  intro x hx
  obtain ⟨e,he⟩ := (mem_filter.mp hx).2
  obtain ⟨he,hxe⟩ := mem_filter.mp he
  rcases hcut e he with h|h
  · exact h hxe
  exact (hs ⟨S, hw, ⟨e,within_iff.mpr ⟨he,h⟩⟩, hcut⟩).elim

lemma grow_cycle {S : Finset (Fin n)} (ha : Simple A) (hs : ¬ Split A) (hp : 0 < S.card)
    (hw : S.card ≤ (within A S).card) : (active A).card ≤ (edges A).card := by
  by_cases ht : active A ⊆ S
  · exact (card_le_card ht).trans (hw.trans (card_le_card (filter_subset _ _)))
  obtain ⟨i,hi,j,hj,hij⟩ := active_cross ha hs (card_pos.mp (hp.trans_le hw)) ht
  have hlt := grow ha hi hj hij
  apply grow_cycle (S := insert j S) ha hs
  · rw [card_insert_of_notMem hj]
    omega
  rw [card_insert_of_notMem hj]
  omega
termination_by n - S.card
decreasing_by
  have h := card_le_univ (insert j S)
  rw [card_insert_of_notMem hj,Fintype.card_fin] at h
  rw [card_insert_of_notMem hj]
  omega

end PathAux

theorem forest {n : ℕ} {A : Mat n} (ha : Simple A) (hs : ¬ Split A)
    (ht : (edges A).card < (active A).card) : ∀ k, ¬ alternate A k := by
  classical
  intro k hk
  have h : ∃ j, alternate A j := ⟨k,hk⟩
  obtain ⟨S,he,hw,_⟩ := PathAux.cycle_set ha (Nat.find_spec h)
    (fun _ hj => Nat.find_min h hj)
  exact ht.not_ge (PathAux.grow_cycle ha hs (by rw [he]; omega) hw)

namespace PathAux

variable {n : ℕ} {A : Mat n} {x y z : Fin n}

lemma triangle_edges (ha : Simple A) (h3 : (edges A).card = 3)
    (hxy : A x y = 1) (hyz : A y z = 1) (hzx : A z x = 1) : triangle A := by
  have diff (u v : Fin n) (h : A u v = 1) : u ≠ v := by
    rintro rfl
    rw [ha.1] at h
    contradiction
  have h₁ := diff x y hxy
  have h₂ := diff y z hyz
  have h₃ := diff z x hzx
  have pm (u v : Fin n) (h : A u v = 1) : pair u v ∈ edges A := by
    rcases lt_or_gt_of_ne (diff u v h) with huv|hvu
    · rw [pair, min_eq_left huv.le, max_eq_right huv.le]
      exact edge_iff.mpr ⟨huv,h⟩
    rw [pair, min_eq_right hvu.le, max_eq_left hvu.le]
    exact edge_iff.mpr ⟨hvu,(ha.2.1 _ _).trans h⟩
  have pe (u v : Fin n) : ends (pair u v) = {u,v} := by
    rcases le_total u v with h|h
    · rw [pair, min_eq_left h, max_eq_right h]
      rfl
    rw [pair, min_eq_right h, max_eq_left h]
    exact pair_comm _ _
  have different (u v w : Fin n) (h : u ≠ v) (h' : u ≠ w) :
      pair u v ≠ pair v w := by
    intro he
    have hm : u ∈ ends (pair u v) := by simp [pe]
    rw [he,pe] at hm
    simp [h,h'] at hm
  refine ⟨![x,y,z], ?_, ?_⟩
  · simp [Function.Injective, Fin.forall_fin_succ, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]
  change edges A = {pair x y, pair y z, pair z x}
  symm
  apply eq_of_subset_of_card_le
  · simp [insert_subset_iff, pm _ _ hxy, pm _ _ hyz, pm _ _ hzx]
  have h₄ : pair x y ∉ ({pair y z, pair z x} : Finset (Pair n)) := by
    simp [different x y z h₁ h₃.symm, (different z x y h₃ h₂.symm).symm]
  rw [h3,card_insert_of_notMem h₄,card_pair (different y z x h₂ h₁.symm)]

lemma triangle_of_two (ha : Simple A) (h3 : (edges A).card = 3)
    (hg : alternate A 2) : triangle A := by
  obtain ⟨e,he,hp⟩ := hg
  obtain ⟨z,hz,hz'⟩ := (step_iff (k := 1) (CycleAux.del_simple ha e)).mp hp
  rw [pow_one] at hz'
  have h₁ : A e.1 z = 1 := by
    simp only [del,Matrix.of_apply] at hz
    split at hz
    · contradiction
    exact hz
  have h₂ : A z e.2 = 1 := by
    simp only [del,Matrix.of_apply] at hz'
    split at hz'
    · omega
    rcases ha.2.2 z e.2 with h|h
    · omega
    exact h
  exact triangle_edges ha h3 h₁ h₂ ((ha.2.1 _ _).trans (edge_iff.mp he).2)

end PathAux

theorem full_cycle {n : ℕ} {A : Mat n} (ha : Simple A) (hm : 0 < (edges A).card)
    (hh : ∀ k, k+1 < (edges A).card → ¬ alternate A k)
    (hg : alternate A ((edges A).card - 1)) :
    four A ∧ ((edges A).card = 3 → triangle A) := by
  obtain ⟨S,hs,hw,hd⟩ := PathAux.cycle_set ha hg (fun j hj => hh j (by omega))
  have hm' : S.card = (edges A).card := by omega
  have hw' : within A S = edges A :=
    eq_of_subset_of_card_le (filter_subset _ _) (hm' ▸ hw)
  have hdeg (i : Fin n) (hi : i ∈ S) : (star A i).card = 2 := by
    have h : (star A i).card = (nbr A S i).card := by
      simpa only [hw', star, hit] using hit_card ha hi
    rw [h]
    apply (hd i hi).antisymm'
    by_contra! hlt
    have hsum : (∑ _j ∈ S, 2 : ℕ) < ∑ j ∈ S, (nbr A S j).card :=
      sum_lt_sum hd ⟨i,hi,hlt⟩
    rw [sum_const, smul_eq_mul, handshake ha, hw', hm'] at hsum
    exact hsum.false
  constructor
  · intro e he
    have hmS : e ∈ within A S := by rw [hw']; exact he
    obtain ⟨hx,hy⟩ := ends_sub.mp (within_iff.mp hmS).2
    rw [score,hdeg _ hx,hdeg _ hy]
  intro h3
  rw [h3] at hg
  exact PathAux.triangle_of_two ha h3 hg

end GraphPolynomial
