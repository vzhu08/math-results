import AstraLive.Common

namespace SmartGame.Cert

set_option maxRecDepth 4096 in
theorem upper :
    ((List.range 31).all fun n => (layer n).all fun p =>
      !(allowed p).isEmpty) = true ∧
    layer 31 ≠ [] ∧ ((layer 31).all fun p => p == 2^24) = true := by
  decide +kernel

end SmartGame.Cert
