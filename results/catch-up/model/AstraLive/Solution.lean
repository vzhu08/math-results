import AstraLive.Defs

namespace CatchUpCertificate

section

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem row00 :
    ([0, 1, 2, 3] : List Nat).map (V twiceH) = [-2, -3, -4, -5] := by
  decide +kernel

private theorem row04 :
    ([4, 5, 6, 7] : List Nat).map (V twiceH) = [-2, -3, -4, -5] := by
  decide +kernel

private theorem row08 :
    ([8, 9, 10, 11] : List Nat).map (V twiceH) = [-6, -7, -4, -5] := by
  decide +kernel

private theorem row12 :
    ([12, 13, 14, 15] : List Nat).map (V twiceH) = [-6, -7, -4, -5] := by
  decide +kernel

private theorem row16 :
    ([16, 17, 18, 19] : List Nat).map (V twiceH) = [-2, -3, -4, -5] := by
  decide +kernel

private theorem row20 :
    ([20, 21, 22, 23] : List Nat).map (V twiceH) = [-6, -7, -8, -9] := by
  decide +kernel

private theorem row24 :
    ([24, 25, 26, 27] : List Nat).map (V twiceH) = [-10, -11, -12, -5] := by
  decide +kernel

end

private theorem joinRows {a b : List Nat} {s t : List Int}
    (ha : a.map (V twiceH) = s) (hb : b.map (V twiceH) = t) :
    (a ++ b).map (V twiceH) = s ++ t := by
  rw [List.map_append, ha, hb]

theorem bounded_certificate :
    (List.range 28).map (V twiceH) =
      [-2, -3, -4, -5, -2, -3, -4, -5,
       -6, -7, -4, -5, -6, -7, -4, -5,
       -2, -3, -4, -5, -6, -7, -8, -9,
       -10, -11, -12, -5] :=
  joinRows (joinRows (joinRows row00 row04) (joinRows row08 row12))
    (joinRows (joinRows row16 row20) row24)

end CatchUpCertificate
