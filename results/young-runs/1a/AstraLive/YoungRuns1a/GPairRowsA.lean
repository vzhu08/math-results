import AstraLive.YoungRuns1a.GJetNormal
import AstraLive.YoungRuns1a.GSparseTransport

namespace YoungRuns1a.GJet

set_option maxHeartbeats 9000000
set_option maxRecDepth 16384

def leftVal0 : GExact :=
  ⟨⟨488637555653/98456006250,55350843731/76576893750⟩,⟨0,0⟩⟩

theorem left_row0 : row left0 rightShort = leftVal0 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal1 : GExact :=
  ⟨⟨5728882946/7032571875,-181137982/574326703125⟩,⟨0,0⟩⟩

theorem left_row1 : row left1 rightShort = leftVal1 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal2 : GExact :=
  ⟨⟨54905112653/1562793750,-560944077613/164093343750⟩,⟨0,0⟩⟩

theorem left_row2 : row left2 rightShort = leftVal2 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal3 : GExact :=
  ⟨⟨98259693075134012020051/23787080782791171693750,-323660065654013806891739/2497643482193073027843750⟩,⟨0,0⟩⟩

theorem left_row3 : row left3 rightShort = leftVal3 := by
  rw [← Sparse.row_decode]
  decide +kernel

end YoungRuns1a.GJet
