import AstraLive.Fibers

noncomputable section
namespace Plane
variable {m k c : ℕ}

private lemma interpolate (f : CNF m k c) (x : Vars m k → ℝ) (y : Fin (m+1) → ℝ)
    {Y t a b : ℝ} (hab : a ≤ b) (hr : ∀ p ∈ Set.Icc a b, Y ≤ |p|)
    (ha : height (count m k c) (cost f x y) (y 0) Y a ≤ t/2)
    (hb : t/2 ≤ height (count m k c) (cost f x y) (y 0) Y b) :
    (Y,t) ∈ Set.range (planeMap f) := by
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc hab
    (height_cont (count m k c) (cost f x y) (y 0) Y).continuousOn
    (show t/2 ∈ Set.Icc _ _ from ⟨ha,hb⟩)
  refine ⟨(p,|p|-Y,x,y),?_⟩
  change (|p|-abs (|p|-Y),2*height (count m k c) (cost f x y) (y 0) (|p|-abs (|p|-Y)) p) = _
  rw [abs_of_nonneg (sub_nonneg.mpr (hr p hp)),sub_sub_cancel,he]
  congr 1
  ring

lemma onto_of_true {f : CNF m k c} (hf : trueQ f) : Function.Surjective (planeMap f) := by
  rintro ⟨Y,t⟩
  change (Y,t) ∈ Set.range (planeMap f)
  have hM := (count_pos m k c).le
  obtain ⟨R,h0,hR,hL,hH⟩ := endpoints _ _ 3 Y (t/2) hM
    (cost_bounds f (fun _ => 6) (fun _ => 3))
  rcases le_or_gt Y 0 with hy|hy
  · exact interpolate f (fun _ => 6) (fun _ => 3) (neg_le_self h0)
      (fun p _ => hy.trans (abs_nonneg p)) hL hH
  rcases le_or_gt t 0 with ht|ht
  · refine interpolate f (fun _ => 6) (fun _ => 3) (b := -2*Y) (by linarith : -R ≤ -2*Y)
      (fun p hp => by linarith [hp.2,neg_le_abs p]) hL ?_
    rw [saturated]
    exact le_trans (by linarith : t/2 ≤ 0) (negative_contact hM hy)
  obtain ⟨x,y,hw,hv⟩ := realize hf (ramp (Y-1)) ⟨ramp_nn _,ramp_le _⟩
  obtain ⟨T,_,hT,_,hB⟩ := endpoints _ _ (y 0) Y (t/2) hM (cost_bounds f x y)
  refine interpolate f x y (show Y ≤ T by linarith)
    (fun p h => h.1.trans (le_abs_self p)) ?_ hB
  rw [hw,hv,positive_contact _ hy]
  linarith

end Plane
