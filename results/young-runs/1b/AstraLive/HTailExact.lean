import AstraLive.HBulkTransport
import AstraLive.HTailRows

namespace YoungRuns.HJet

theorem norm_exact : total tailTerms tailTerms = normValue := by
  rw [tail_normal]
  conv_lhs => lhs; rw [tailShort]
  simp only [total,List.foldr_cons,List.foldr_nil,← Bulk.row_decode,
    tailRow0,tailRow1,tailRow2,tailRow3,tailRow4,tailRow5,
    tailRow6,tailRow7,tailRow8,tailRow9,tailRow10,tailRow11]
  decide +kernel

end YoungRuns.HJet
