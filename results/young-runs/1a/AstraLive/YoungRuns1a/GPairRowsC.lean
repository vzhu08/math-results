import AstraLive.YoungRuns1a.GPairRowsB
import AstraLive.YoungRuns1a.GSparseTransport

namespace YoungRuns1a.GJet

set_option maxHeartbeats 9000000
set_option maxRecDepth 16384

def leftVal8 : GExact :=
  ⟨⟨-57181873538/5469778125,-7059845194/9116296875⟩,⟨0,0⟩⟩

theorem left_row8 : row left8 rightShort = leftVal8 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal9 : GExact :=
  ⟨⟨-2080407031/781396875,-4101233354/9116296875⟩,⟨0,0⟩⟩

theorem left_row9 : row left9 rightShort = leftVal9 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal10 : GExact :=
  ⟨⟨-45896398558/1823259375,22251271144/9116296875⟩,⟨0,0⟩⟩

theorem left_row10 : row left10 rightShort = leftVal10 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal11 : GExact :=
  ⟨⟨-103922664719145379920059/23787080782791171693750,2136495380622357055033531/2497643482193073027843750⟩,⟨0,0⟩⟩

theorem left_row11 : row left11 rightShort = leftVal11 := by
  rw [← Sparse.row_decode]
  decide +kernel

end YoungRuns1a.GJet
