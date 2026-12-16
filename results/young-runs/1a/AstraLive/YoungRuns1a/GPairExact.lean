import AstraLive.YoungRuns1a.GPairRowsC
import AstraLive.YoungRuns1a.LocalModelDefinition

namespace YoungRuns1a.GJet

theorem left_sum (qs : List Term) :
    total leftShort qs =
      row left0 qs + (row left1 qs + (row left2 qs +
      (row left3 qs + (row left4 qs + (row left5 qs +
      (row left6 qs + (row left7 qs + (row left8 qs +
      (row left9 qs + (row left10 qs + (row left11 qs +
      (0)))))))))))) := rfl

theorem pairing_exact :
    total leftTerms rightTerms - (atMass rightTerms).d = pairValue := by
  rw [mass_normal,left_normal,right_normal,left_sum,
    left_row0,left_row1,left_row2,left_row3,
    left_row4,left_row5,left_row6,
    left_row7,left_row8,left_row9,
    left_row10,left_row11]
  decide +kernel

theorem pairing_interpret : pairValue.val = (cornerPairing : ℂ) := by
  simp only [GExact.val,pairValue,Q105.zero_real]
  unfold Q105.real cornerPairing
  push_cast
  ring

end YoungRuns1a.GJet
