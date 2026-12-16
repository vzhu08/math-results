import AstraLive.YoungRuns1a.GPairRowsA
import AstraLive.YoungRuns1a.GSparseTransport

namespace YoungRuns1a.GJet

set_option maxHeartbeats 9000000
set_option maxRecDepth 16384

def leftVal4 : GExact :=
  ⟨⟨-107242446232/49228003125,-321260512192/574326703125⟩,⟨0,0⟩⟩

theorem left_row4 : row left4 rightShort = leftVal4 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal5 : GExact :=
  ⟨⟨1699713541181/98456006250,71344435793/76576893750⟩,⟨0,0⟩⟩

theorem left_row5 : row left5 rightShort = leftVal5 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal6 : GExact :=
  ⟨⟨27205068131/520931250,-834260369653/164093343750⟩,⟨0,0⟩⟩

theorem left_row6 : row left6 rightShort = leftVal6 := by
  rw [← Sparse.row_decode]
  decide +kernel

def leftVal7 : GExact :=
  ⟨⟨13820568003675113998/9155920239719465625,-81457905010885291934/137338803595791984375⟩,⟨0,0⟩⟩

theorem left_row7 : row left7 rightShort = leftVal7 := by
  rw [← Sparse.row_decode]
  decide +kernel

end YoungRuns1a.GJet
