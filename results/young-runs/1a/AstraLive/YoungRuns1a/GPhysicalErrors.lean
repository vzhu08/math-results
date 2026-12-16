import AstraLive.YoungRuns1a.GPhysicalTerms

noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns

namespace Match
variable {x y z : GJet} {u v w : Variable}

theorem hErrors (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    List.Forall₂ (Describes (1/2)) (errorBlock x y z) (errors u v w) := by
  have ha := (hx.hRoots hy).1
  have hb := (hy.hRoots hz).1
  have hd := (hy.hRoots hz).2.inv outer_center_ne
  have hi := (hScale.mul (hx.hI hy hz)).germ
  have hj := (hScale.mul (hx.hJ hy hz)).germ
  have jp := (hz.hPart den_center negativeRate).germ
  have jn := (hz.hPart den_center positiveRate).germ
  have ip := (hb.hPart inner_den negativeRate).germ
  have ineg := (hb.hPart inner_den positiveRate).germ
  have tp := (parameter.mul positiveRate).germ
  have tn := (parameter.mul negativeRate).germ
  have dp := ((parameter.mul hd).mul positiveRate).germ
  have dn := ((parameter.mul hd).mul negativeRate).germ
  have ha' : ‖innerRoot (1/2) (u 0) (v 0)‖ ≤ 1/2 := by
    rw [hx.at_zero,hy.at_zero]
    exact inner_small.le.trans (by norm_num)
  let d := (outerRoot (1/2) (v 0) (w 0))⁻¹
  have hd' : ‖d‖ ≤ 1/2 := by
    unfold d
    rw [hy.at_zero,hz.at_zero]
    exact outer_inverse_small
  have hh (r : ℂ) (hr : ‖r‖ = 1) : ‖((1/2):ℂ)*r‖ ≤ 1/2 ∧
      ‖((1/2):ℂ)*d*r‖ ≤ 1/2 := by
    have h : ‖((1/2):ℂ)*r‖ ≤ 1/2 := by
      rw [norm_mul,hr]
      norm_num
    exact ⟨h,by
      rw [mul_right_comm, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hd'.trans (by norm_num))).trans h⟩
  obtain ⟨hp,hp'⟩ := hh _ rates_norm.1
  obtain ⟨hn,hn'⟩ := hh _ rates_norm.2
  exact .cons ⟨hi.mul jp,ha.germ,tp,ha',hp⟩
    (.cons ⟨(hi.mul jn).neg,ha.germ,tn,ha',hn⟩
      (.cons ⟨hj.mul ip,dp,hd.germ,hp',hd'⟩
        (.cons ⟨(hj.mul ineg).neg,dn,hd.germ,hn',hd'⟩ .nil)))

theorem hCube : Germ cube (fun s => s*s*s) :=
  (input.germ.mul input.germ).mul input.germ

theorem hFixed {r q : ℂ} (h : Match x (fun _ => r) r) (k : Match y (fun _ => q) q)
    (hr : r ≠ 0) : Germ (adjustPart x y) (fixedPart r q) :=
  (((hCube.mul parameter.germ).mul k.germ).mul
    ((positiveRate.sub negativeRate).germ.inv rates_ne)).mul
    (Germ.one.add ((parameter.mul h).germ.inv (mul_ne_zero (by norm_num) hr)))

theorem hFixedModes : List.Forall₂ (Describes (1/2)) adjustTerms fixedModes := by
  have h₀ : ‖(0:ℂ)‖ ≤ 1/2 := by norm_num
  have hp : ‖(1/2:ℂ)*rateP‖ ≤ 1/2 := by rw [norm_mul,rates_norm.1]; norm_num
  have hn : ‖(1/2:ℂ)*rateN‖ ≤ 1/2 := by rw [norm_mul,rates_norm.2]; norm_num
  exact .cons ⟨hFixed positiveRate negativeRate rateP_ne,Germ.zero,
    (parameter.mul positiveRate).germ,h₀,hp⟩
    (.cons ⟨(hFixed negativeRate positiveRate rateN_ne).neg,Germ.zero,
      (parameter.mul negativeRate).germ,h₀,hn⟩
      (.cons ⟨hCube,Germ.zero,Germ.zero,h₀,h₀⟩ .nil))

end Match

private theorem join {a : ℝ} {ps qs : List Term} {us vs : List Mode}
    (h : List.Forall₂ (Describes a) ps us) (k : List.Forall₂ (Describes a) qs vs) :
    List.Forall₂ (Describes a) (ps ++ qs) (us ++ vs) := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact .cons h ih

theorem describes_left : List.Forall₂ (Describes 1) leftTerms leftModes := by
  have hu : Match plus lineP 1 := Match.three_inputs.1
  have hv : Match (num 1) lineO 1 := Match.one
  have hw : Match minus lineN 1 := Match.three_inputs.2
  have h : List.Forall₂ (Describes 1) (allTerms fieldBlock) (packets fields) :=
    join (join (hu.hFields hv hw) (hv.hFields hw hu)) (hw.hFields hu hv)
  unfold leftTerms leftModes
  generalize allTerms fieldBlock = ps, packets fields = vs at *
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons a.swap ih

theorem describes_right : List.Forall₂ (Describes (1/2)) rightTerms rightModes := by
  have hu : Match plus lineP 1 := Match.three_inputs.1
  have hv : Match (num 1) lineO 1 := Match.one
  have hw : Match minus lineN 1 := Match.three_inputs.2
  exact join (join (join (hu.hErrors hv hw) (hv.hErrors hw hu)) (hw.hErrors hu hv)) Match.hFixedModes

theorem describes_tail : List.Forall₂ (Describes (1/2)) tailTerms tailModes := by
  have h := describes_right
  unfold tailTerms tailModes
  generalize rightTerms = ps, rightModes = vs at *
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons (a.tail (by norm_num)) ih

theorem pairing_extract : Extracts (total leftTerms rightTerms) (pairSum leftModes rightModes) :=
  extracts_total describes_left describes_right le_rfl (by norm_num)

theorem norm_extract : Extracts (total tailTerms tailTerms) (pairSum tailModes tailModes) :=
  extracts_total describes_tail describes_tail (by norm_num) (by norm_num)

end YoungRuns1a.GJet
