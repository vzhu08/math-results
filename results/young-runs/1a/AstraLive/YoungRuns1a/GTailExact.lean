import AstraLive.YoungRuns1a.GTailRowsC
import AstraLive.YoungRuns1a.LocalModelDefinition

namespace YoungRuns1a.GJet

theorem tail_sum (qs : List Term) :
    total tailShort qs =
      row tail0 qs + (row tail1 qs + (row tail2 qs +
      (row tail3 qs + (row tail4 qs + (row tail5 qs +
      (row tail6 qs + (row tail7 qs + (row tail8 qs +
      (row tail9 qs + (row tail10 qs + (row tail11 qs +
      (row tail12 qs + (row tail13 qs + (row tail14 qs +
      (0))))))))))))))) := rfl

theorem norm_exact :
    total tailTerms tailTerms = normValue := by
  rw [tail_normal,tail_sum,
    tail_row0,tail_row1,tail_row2,tail_row3,
    tail_row4,tail_row5,tail_row6,
    tail_row7,tail_row8,tail_row9,
    tail_row10,tail_row11,tail_row12,
    tail_row13,tail_row14]
  decide +kernel

theorem norm_interpret : normValue.val = (cornerTailSq : ℂ) := by
  simp only [GExact.val,normValue,Q105.zero_real]
  unfold Q105.real cornerTailSq
  push_cast
  ring

end YoungRuns1a.GJet
