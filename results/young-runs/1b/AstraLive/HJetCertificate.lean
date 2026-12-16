import AstraLive.HJetFormula

namespace YoungRuns.HJet

set_option maxHeartbeats 1600000 in
theorem origin_exact : origin.d = originValue := by decide +kernel

end YoungRuns.HJet
