import AstraLive.Base
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
open scoped Classical
noncomputable section
namespace RwgMst
variable {n K : ℕ}

private def atom (p : ℝ) (x : Fin (K + 1)) : ℝ :=
  if x.val = 0 then 1 - p else p / K

private def early (t : ℕ) (x : Fin (K + 1)) : Prop := x.val ≠ 0 ∧ x.val ≤ t

private theorem sum_early (p : ℝ) (t : ℕ) (ht : t ≤ K) :
    (∑ x : Fin (K+1), if early t x then atom p x else 0) = (t : ℝ) * (p / K) := by
  have hc : (univ.filter (early (K := K) t)).card = t := by
    have : (univ.filter (early (K := K) t)).card = (Icc 1 t).card := by
      refine card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        obtain ⟨h0, hle⟩ := (mem_filter.mp hx).2
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, hle⟩
      · exact fun _ _ _ _ h => Fin.ext h
      · intro i hi
        obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
        refine ⟨⟨i, Nat.lt_succ_of_le (h₂.trans ht)⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
        exact ⟨Nat.ne_of_gt h₁, h₂⟩
    simpa [Nat.card_Icc] using this
  rw [← sum_filter]
  calc
    _ = ∑ _x ∈ univ.filter (early (K := K) t), p / (K : ℝ) := by
      apply sum_congr rfl
      intro x hx
      exact ite_eq_right (mem_filter.mp hx).2.1
    _ = _ := by rw [sum_const, hc, nsmul_eq_mul]

private theorem sum_atom (p : ℝ) (hK : 0 < K) :
    (∑ x : Fin (K+1), atom p x) = 1 := by
  have hk : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  calc
    _ = ∑ x : Fin (K+1), ((if x = 0 then 1 - p else 0) +
        (if early K x then atom p x else 0)) := by
      apply sum_congr rfl
      intro x _
      by_cases h : x = 0
      · subst x
        simp [atom, early]
      · have hx : x.val ≠ 0 := fun hz => h (Fin.ext hz)
        simp [h, early, hx, Nat.le_of_lt_succ x.isLt]
    _ = 1 := by
      rw [sum_add_distrib, sum_early p K le_rfl, mul_div_cancel₀ p hk]
      simp

private theorem sum_late (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K) :
    (∑ x : Fin (K+1), if ¬ early t x then atom p x else 0) = tail p K t := by
  calc
    _ = ∑ x : Fin (K+1), (atom p x - if early t x then atom p x else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : early t x <;> simp [hx]
    _ = _ := by
      rw [sum_sub_distrib, sum_atom p hK, sum_early p t ht, ← mul_div_assoc, mul_comm (t : ℝ) p]
      rfl

theorem mass_total (p : ℝ) (hK : 0 < K) :
    ∑ w : Sample n K, mass p w = 1 := by
  change (∑ w : Sample n K, ∏ e, atom p (w e)) = 1
  rw [← Fintype.prod_sum (fun (_ : Edge n) (x : Fin (K+1)) => atom p x)]
  simp [sum_atom p hK]

private theorem edgeIn_inj (A : Finset (Fin n)) : Function.Injective (edgeIn A) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · exact (A.orderEmbOfFin rfl).injective (congrArg (fun a : Edge n => a.val.1) h)
  · exact (A.orderEmbOfFin rfl).injective (congrArg (fun a : Edge n => a.val.2) h)

private def crosses (A : Finset (Fin n)) (e : Edge n) : Prop :=
  ¬ (e.val.1 ∈ A ↔ e.val.2 ∈ A)

private theorem internal (A : Finset (Fin n)) (f : Edge A.card) :
    ¬ crosses A (edgeIn A f) :=
  fun h => h (iff_of_true (A.orderEmbOfFin_mem rfl _) (A.orderEmbOfFin_mem rfl _))

/-- Orient a cut edge with its endpoint in A first; the inverse sorts the two endpoints. -/
private theorem card_crosses (A : Finset (Fin n)) :
    (univ.filter (crosses A)).card = A.card * (n - A.card) := by
  suffices (univ.filter (crosses A)).card = (A ×ˢ Aᶜ).card by
    simpa [card_product, card_compl] using this
  refine card_bij (fun e _ => if e.val.1 ∈ A then e.val else e.val.swap) ?_ ?_ ?_
  · intro e he
    have h := (mem_filter.mp he).2
    by_cases h₁ : e.val.1 ∈ A
    · have h₂ : e.val.2 ∉ A := fun h₂ => h (iff_of_true h₁ h₂)
      simp [h₁, h₂]
    · have h₂ : e.val.2 ∈ A := by
        by_contra h₂
        exact h (iff_of_false h₁ h₂)
      simp [h₁, h₂]
  · intro e _ f _ h
    apply Subtype.ext
    by_cases he : e.val.1 ∈ A <;> by_cases hf : f.val.1 ∈ A <;> simp [he, hf] at h
    · exact h
    · have hlt := e.property
      rw [h] at hlt
      exact False.elim ((lt_asymm f.property) hlt)
    · have hlt := f.property
      rw [← h] at hlt
      exact False.elim ((lt_asymm e.property) hlt)
    · exact h
  · rintro ⟨x, y⟩ h
    obtain ⟨hx, hy⟩ := mem_product.mp h
    have h₁ : x ∈ A := hx
    have h₂ : y ∉ A := mem_compl.mp hy
    have hne : x ≠ y := fun hxy => h₂ (hxy ▸ h₁)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨⟨(x,y), hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · exact fun hxy => h₂ (hxy.mp h₁)
      · simp [h₁]
    · refine ⟨⟨(y,x), hgt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · exact fun hyx => h₂ (hyx.mpr h₁)
      · simp [h₂]

private def allowed (t : ℕ) (A : Finset (Fin n)) (u : Sample A.card K)
    (e : Edge n) (x : Fin (K+1)) : Prop :=
  (crosses A e → ¬ early t x) ∧ ∀ f, edgeIn A f = e → x = u f

private theorem allowed_iff (t : ℕ) (A : Finset (Fin n)) (u : Sample A.card K) (w : Sample n K) :
    (∀ e, allowed t A u e (w e)) ↔ isClosed (seen w t) A ∧ induce w A = u := by
  constructor
  · intro h
    constructor
    · intro e he
      by_contra hcut
      exact (h e).1 hcut (mem_filter.mp he).2
    · funext f
      exact (h (edgeIn A f)).2 f rfl
  · rintro ⟨hc, hu⟩ e
    constructor
    · intro hcut he
      exact hcut (hc e (mem_filter.mpr ⟨mem_univ e, he⟩))
    · rintro f rfl
      exact congrFun hu f

private def factor (p : ℝ) (t : ℕ) (A : Finset (Fin n)) (u : Sample A.card K)
    (e : Edge n) (x : Fin (K+1)) : ℝ :=
  if allowed t A u e x then atom p x else 0

private theorem factor_prod (p : ℝ) (t : ℕ) (A : Finset (Fin n)) (u : Sample A.card K)
    (w : Sample n K) :
    (∏ e, factor p t A u e (w e)) =
      if isClosed (seen w t) A ∧ induce w A = u then mass p w else 0 := by
  by_cases h : ∀ e, allowed t A u e (w e)
  · rw [ite_eq_left ((allowed_iff t A u w).mp h)]
    exact prod_congr rfl (fun e _ => ite_eq_left (h e))
  · rw [ite_eq_right ((allowed_iff t A u w).not.mp h)]
    obtain ⟨e, he⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ e) (ite_eq_right he)

private theorem sum_internal (p : ℝ) (t : ℕ) (A : Finset (Fin n)) (u : Sample A.card K)
    (f : Edge A.card) :
    (∑ x, factor p t A u (edgeIn A f) x) = atom p (u f) := by
  have h (x : Fin (K + 1)) : allowed t A u (edgeIn A f) x ↔ x = u f := by
    constructor
    · exact fun hx => hx.2 f rfl
    · intro hx
      refine ⟨fun h => False.elim (internal A f h), ?_⟩
      intro k hk
      rw [edgeIn_inj A hk]
      exact hx
  simp only [factor, h]
  exact Fintype.sum_ite_eq' (u f) (atom p)

private theorem sum_external (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (A : Finset (Fin n)) (u : Sample A.card K) (e : Edge n)
    (he : e ∉ univ.image (edgeIn A)) :
    (∑ x, factor p t A u e x) = if crosses A e then tail p K t else 1 := by
  have h (x : Fin (K+1)) : allowed t A u e x ↔ (crosses A e → ¬ early t x) := by
    refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
    intro f hf
    exact False.elim (he (mem_image.mpr ⟨f, mem_univ _, hf⟩))
  by_cases hcut : crosses A e
  · simp only [factor, h, hcut, true_implies, ite_true]
    exact sum_late p hK t ht
  · simp only [factor, h, hcut, false_implies, ite_true, ite_false]
    exact sum_atom p hK

private theorem sum_factors (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (A : Finset (Fin n)) (u : Sample A.card K) :
    (∑ w : Sample n K, ∏ e, factor p t A u e (w e)) =
      tail p K t ^ (A.card * (n - A.card)) * mass p u := by
  let I := univ.image (edgeIn A)
  have hc : Iᶜ.filter (crosses A) = univ.filter (crosses A) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_compl]
    refine ⟨fun he => he.2, fun he => ⟨?_, he⟩⟩
    intro hmem
    obtain ⟨f, _, rfl⟩ := mem_image.mp hmem
    exact internal A f he
  rw [← Fintype.prod_sum (factor p t A u), ← prod_mul_prod_compl I, mul_comm]
  congr 1
  · calc
      _ = ∏ e ∈ Iᶜ, if crosses A e then tail p K t else 1 :=
        prod_congr rfl fun e he => sum_external p hK t ht A u e (mem_compl.mp he)
      _ = _ := by
        rw [← prod_filter, hc, prod_const, card_crosses]
  · unfold I
    rw [prod_image (edgeIn_inj A).injOn]
    exact prod_congr rfl (fun f _ => sum_internal p t A u f)

/-- For a closed vertex set at threshold t, sum out every edge except the internal
edges. The cut edges each contribute a tail probability and all other external
edges have total mass one. -/
theorem weight_closed (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (A : Finset (Fin n)) (g : Sample A.card K → ℝ) :
    (∑ w : Sample n K, if isClosed (seen w t) A then mass p w * g (induce w A) else 0) =
    tail p K t ^ (A.card * (n - A.card)) * ∑ u : Sample A.card K, mass p u * g u := by
  calc
    _ = ∑ w : Sample n K, ∑ u : Sample A.card K, (∏ e, factor p t A u e (w e)) * g u := by
      apply sum_congr rfl
      intro w _
      by_cases hc : isClosed (seen w t) A
      · simp only [factor_prod, hc, true_and, ite_true, ite_mul, zero_mul]
        exact (Fintype.sum_ite_eq (induce w A) (fun u => mass p w * g u)).symm
      · simp [factor_prod, hc]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro u _
      rw [← sum_mul, sum_factors p hK t ht A u, mul_assoc]

end RwgMst
