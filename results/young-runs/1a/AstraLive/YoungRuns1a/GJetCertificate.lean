import AstraLive.YoungRuns1a.GJetFormula

namespace YoungRuns1a.GJet
open YoungRuns

set_option maxHeartbeats 1600000 in
theorem origin_exact : origin.d = originValue := by decide +kernel

end YoungRuns1a.GJet
