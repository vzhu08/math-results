import AstraLive.PeerQuadrantShift
import AstraLive.PeerWalkKernel

namespace YoungRuns1a
noncomputable section

def L (t : ℂ) : Operator := walkKernel (weightedStep t)

def resolvent (t : ℂ) : Operator := Ring.inverse (L t)

end
end YoungRuns1a
