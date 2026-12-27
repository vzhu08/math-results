import AstraLive.Key
import AstraLive.Rules
import AstraLive.Tables

namespace LogMoment.Deviation

noncomputable section

def Valid (r : Rule) (H : ℝ → ℝ) (β : ℝ) : Prop :=
  ∃ l c : ℝ, Models r β l c ∧ ∀ z : ℝ, 0 < z → 9 ≤ Real.log z →
    let h := Real.log z + 0.3863
    H z = h * (1 + h⁻¹ * (l + h⁻¹ * c))

private lemma log_valid {r : Rule} {b β : ℝ} (hb : 0 < b)
    (h : Models r β (Real.log b - 0.3863) 0) :
    Valid r (fun z => Real.log (b*z)) β := by
  refine ⟨_,_,h,?_⟩
  intro z hz hL d
  have hd : 0 < d := by unfold d; linarith only [hL]
  dsimp only
  rw [Real.log_mul hb.ne' hz.ne', mul_add, mul_inv_cancel_left₀ hd.ne']
  dsimp [d]
  ring

theorem orig_valid : Valid orig (fun z => Real.log (1.469465*z)) (4.0156 / (Real.log 10)^2) :=
  log_valid (by norm_num) orig_models

theorem march_valid : Valid march (fun z => Real.log (1.465416*z)) 0.75739 :=
  log_valid (by norm_num) march_models

theorem rev_valid : Valid rev (fun z => Real.log (1.470*z)) 0.75739 :=
  log_valid (by norm_num) rev_models

theorem short_valid : Valid short (fun z => Real.log z + 0.384) 0.75739 := by
  refine ⟨_,_,short_models,?_⟩
  intro z _ hL d
  have hd : 0 < d := by unfold d; linarith only [hL]
  rw [mul_add, mul_inv_cancel_left₀ hd.ne']
  dsimp [d]
  ring

theorem corr_valid : Valid corr
    (fun z => let h := Real.log z + 0.3863
              h - 0.052 / h) 0.75739 := by
  refine ⟨_,_,corr_models,?_⟩
  intro z _ hL d
  have hd : 0 < d := by unfold d; linarith only [hL]
  rw [mul_add, mul_inv_cancel_left₀ hd.ne']
  dsimp [d]
  ring

def ratio (twin : Bool) (H : ℝ → ℝ) (β z : ℝ) :=
  if twin then constantA *
    ((∫ u in Set.Icc (1:ℝ) 2, ((Real.log z + Real.log u)⁻¹)^2) +
     (adjust (Real.log (2*z)) - adjust (Real.log z)) / z) * β * (H z)^2
  else (∫ u in Set.Icc (1:ℝ) 2, (Real.log z + Real.log u)⁻¹) * H z

private theorem factor_ratio {r : Rule} {H : ℝ → ℝ} {β z : ℝ}
    (h : Valid r H β) (twin : Bool) (Y : Box) (hz : 0 < z) (hL : 9 ≤ Real.log z)
    (hy : Y.Holds (Real.log z + 0.3863)⁻¹) :
    ∃ v : ℝ, Represents (node r twin Y) (Real.log z + 0.3863)⁻¹ v ∧
      ratio twin H β z = v * keyValue twin z := by
  obtain ⟨l,c,hr,he⟩ := h
  refine ⟨_, node_rep r β l c _ _ Y twin hr A_holds hy, ?_⟩
  have hH := he z hz hL
  dsimp only at hH
  cases twin <;> simp only [keyValue, ratio, hH, Bool.false_eq_true, ite_false, ite_true] <;> ring

private lemma both_rows {r s : Rule} {H G : ℝ → ℝ} {β γ : ℝ}
    (hr : Valid r H β) (hs : Valid s G γ)
    (i : ℕ) (hi : 4 ≤ i) (z : ℝ) (hz : (10:ℝ)^i ≤ z) (hz' : z ≤ (10:ℝ)^(i+1))
    (twin : Bool) :
    (row r s twin i).1.Holds (ratio twin H β z + ratio twin G γ z - 2) ∧
    (row r s twin i).2.Holds (ratio twin H β z - ratio twin G γ z) := by
  have hp := (show 0 < (10:ℝ)^i by positivity).trans_le hz
  obtain ⟨hL, hy⟩ := decade_holds i hi z hz hz'
  obtain ⟨u, hu, eu⟩ := factor_ratio hr twin _ hp hL hy
  obtain ⟨v, hv, ev⟩ := factor_ratio hs twin _ hp hL hy
  obtain ⟨t, ht, et⟩ := tail_holds two_holds twin _ _ hy
  obtain ⟨e, he, ee⟩ := key_approx i z hz hL twin
  have h := coefficient_holds two_holds twin 1
  rw [eu, ev, ee, et]
  exact ⟨evaluate_holds twin false _ _ _ _ _ _ _ _ _ _ _ hu hv hy h ht he,
    evaluate_holds twin true _ _ _ _ _ _ _ _ _ _ _ hu hv hy h ht he⟩

def spread (N : ℕ) (x : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (f (x i) - f (x j))^2

theorem wins {a N : ℕ} {x : ℕ → ℝ} (ha : 4 ≤ a)
    (hx : ∀ i < N, (10:ℝ)^(a+i) ≤ x i ∧ x i ≤ (10:ℝ)^(a+i+1))
    {r s : Rule} {H G : ℝ → ℝ} {β γ : ℝ}
    (hr : Valid r H β) (hs : Valid s G γ) (h : Tests r s a N) :
    spread N x (ratio false G γ) < spread N x (ratio false H β) ∧
    spread N x (ratio true G γ) < spread N x (ratio true H β) := by
  have hrows (twin : Bool) (i : ℕ) (hi : i < N) :=
    both_rows hr hs (a+i) (by omega) (x i) (hx i hi).1 (hx i hi).2 twin
  constructor
  · exact compare_scores (fun i => row r s false (a+i)) N (fun i => ratio false H β (x i))
      (fun i => ratio false G γ (x i)) (hrows false) h.1
  · exact compare_scores (fun i => row r s true (a+i)) N (fun i => ratio true H β (x i))
      (fun i => ratio true G γ (x i)) (hrows true) h.2

end
end LogMoment.Deviation
