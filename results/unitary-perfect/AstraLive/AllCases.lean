import AstraLive.Cases16
import AstraLive.Cases17

set_option maxHeartbeats 0
set_option maxRecDepth 8192
namespace Unitary
theorem allCases : Block 1 167 := by
  refine combine block0 ?_
  refine combine block1 ?_
  refine combine block2 ?_
  refine combine block3 ?_
  refine combine block4 ?_
  refine combine block5 ?_
  refine combine block6 ?_
  refine combine block7 ?_
  refine combine block8 ?_
  refine combine block9 ?_
  refine combine block10 ?_
  refine combine block11 ?_
  refine combine block12 ?_
  refine combine block13 ?_
  refine combine block14 ?_
  refine combine block15 ?_
  refine combine block16 ?_
  exact block17
end Unitary
