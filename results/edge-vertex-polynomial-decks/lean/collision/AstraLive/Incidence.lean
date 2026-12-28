import AstraLive.GraphBase

open Finset
noncomputable section
namespace GraphPolynomial
namespace Peel
variable {n : ℕ} {A : Mat n} {S T : Finset (Fin n)} {x y : Fin n} {e f : Pair n}

@[simp] lemma edge_iff : e ∈ edges A ↔ e.1 < e.2 ∧ A e.1 e.2 = 1 := by
  simp [edges]

@[simp] lemma in_ends : x ∈ ends e ↔ x = e.1 ∨ x = e.2 := by simp [ends]

@[simp] lemma ends_sub : ends e ⊆ S ↔ e.1 ∈ S ∧ e.2 ∈ S := by simp [ends, insert_subset_iff]

@[simp] lemma within_iff : e ∈ within A S ↔ e ∈ edges A ∧ ends e ⊆ S := by
  exact mem_filter

@[simp] lemma all_edges (A : Mat n) : within A univ = edges A := by
  ext e
  simp [within]

lemma ends_eq (he : e ∈ edges A) (hf : f ∈ edges A)
    (h : ends e = ends f) : e = f := by
  have ha := (edge_iff.mp he).1
  have hb := (edge_iff.mp hf).1
  have h₁ : e.1 ∈ ends f := h ▸ (in_ends.mpr (Or.inl rfl) : e.1 ∈ ends e)
  have h₂ : e.2 ∈ ends f := h ▸ (in_ends.mpr (Or.inr rfl) : e.2 ∈ ends e)
  rw [in_ends] at h₁ h₂
  apply Prod.ext <;> omega

lemma edge_of_adj (ha : Simple A) (hxy : A x y = 1) :
    ∃ e ∈ edges A, ends e = {x,y} := by
  rcases lt_trichotomy x y with l|rfl|l
  · exact ⟨(x,y), edge_iff.mpr ⟨l,hxy⟩,rfl⟩
  · rw [ha.1] at hxy
    contradiction
  · exact ⟨(y,x), edge_iff.mpr ⟨l,(ha.2.1 y x).trans hxy⟩, pair_comm _ _⟩

def hit (F : Finset (Pair n)) (x : Fin n) := F.filter fun e => x ∈ ends e

lemma at_end (ha : Simple A) (he : e ∈ within A S) (hx : x ∈ ends e) :
    ∃ y ∈ nbr A S x, ends e = {x,y} := by
  obtain ⟨he,hs⟩ := within_iff.mp he
  obtain ⟨-,he⟩ := edge_iff.mp he
  obtain ⟨h₁,h₂⟩ := ends_sub.mp hs
  rcases in_ends.mp hx with rfl|rfl
  · exact ⟨_, mem_filter.mpr ⟨h₂,he⟩,rfl⟩
  · exact ⟨_, mem_filter.mpr ⟨h₁,(ha.2.1 _ _).trans he⟩, pair_comm _ _⟩

lemma hit_card (ha : Simple A) (hx : x ∈ S) :
    (hit (within A S) x).card = (nbr A S x).card := by
  let g (e : Pair n) := if x = e.1 then e.2 else e.1
  have hg (e : Pair n) (he : e ∈ hit (within A S) x) :
      g e ∈ nbr A S x ∧ ends e = {x,g e} := by
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨he,hs⟩ := within_iff.mp he
    obtain ⟨hl,hae⟩ := edge_iff.mp he
    obtain ⟨h₁,h₂⟩ := ends_sub.mp hs
    rcases in_ends.mp h with rfl|rfl
    · simp only [g, ite_true]
      exact ⟨mem_filter.mpr ⟨h₂,hae⟩,rfl⟩
    · simp only [g, ite_eq_right hl.ne']
      exact ⟨mem_filter.mpr ⟨h₁,(ha.2.1 _ _).trans hae⟩,pair_comm _ _⟩
  apply card_bij (fun e _ => g e) (fun e he => (hg e he).1)
  · intro e he f hf h
    apply ends_eq (within_iff.mp (mem_filter.mp he).1).1 (within_iff.mp (mem_filter.mp hf).1).1
    rw [(hg _ he).2, (hg _ hf).2, show g e = g f from h]
  · intro y hy
    obtain ⟨hy,hae⟩ := mem_filter.mp hy
    obtain ⟨e,he,h⟩ := edge_of_adj ha hae
    have hm : e ∈ hit (within A S) x :=
      mem_filter.mpr ⟨within_iff.mpr ⟨he, by rw [h]; simp [insert_subset_iff,hx,hy]⟩,by rw [h]; simp⟩
    refine ⟨e,hm,?_⟩
    have hne : y ≠ x := by rintro rfl; rw [ha.1] at hae; contradiction
    have hy' : y ∈ ends e := by rw [h]; simp
    rw [(hg _ hm).2] at hy'
    exact ((mem_insert.mp hy').resolve_left hne |> mem_singleton.mp).symm

def deg (A : Mat n) (x : Fin n) := (star A x).card

lemma deg_eq (ha : Simple A) (x : Fin n) : deg A x = (nbr A univ x).card := by
  simpa only [all_edges, deg, star, hit] using hit_card ha (mem_univ x)

lemma incidences (F : Finset (Pair n)) (hF : F ⊆ within A S) (w : Fin n → ℕ) :
    ∑ x ∈ S, (hit F x).card * w x = ∑ e ∈ F, (w e.1 + w e.2) := by
  have hsum (x : Fin n) : (hit F x).card * w x =
      ∑ e ∈ F, if x ∈ ends e then w x else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    rfl
  simp_rw [hsum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  obtain ⟨h,hs⟩ := within_iff.mp (hF he)
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs]
  exact sum_pair (edge_iff.mp h).1.ne

lemma handshake (ha : Simple A) (S : Finset (Fin n)) :
    ∑ x ∈ S, (nbr A S x).card = (within A S).card * 2 := by
  have h := incidences (within A S) Subset.rfl (fun _ => 1)
  simpa only [mul_one, sum_const, smul_eq_mul] using
    (sum_congr (s₁ := S) rfl (fun x hx => (hit_card ha hx).symm)).trans
      (by simpa only [mul_one, sum_const, smul_eq_mul] using h :
        ∑ x ∈ S, (hit (within A S) x).card = (within A S).card * 2)

end Peel
end GraphPolynomial
