import AstraLive.HBulkTransport
import AstraLive.HPairRows

namespace YoungRuns.HJet

theorem pair_exact : total leftTerms rightTerms = pairValue := by
  rw [left_normal, right_normal, leftShort]
  simp only [total,List.foldr_cons,List.foldr_nil,← Bulk.row_decode,
    leftRow0,leftRow1,leftRow2,leftRow3,leftRow4,leftRow5,
    leftRow6,leftRow7,leftRow8,leftRow9,leftRow10,leftRow11]
  decide +kernel

end YoungRuns.HJet
