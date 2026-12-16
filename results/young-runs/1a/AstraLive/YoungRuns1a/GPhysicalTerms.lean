import AstraLive.YoungRuns1a.GPoles
import AstraLive.YoungRuns1a.GJetPair

/-! Identify all three cyclic packets as families of geometric columns.
The two ratios in a field packet have norm at most one at the center.
For an error packet both ratios are strictly contracting. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns

abbrev Variable := ℂ → ℂ
def lineP (s : ℂ) := 1+s
def lineO (_ : ℂ) : ℂ := 1
def lineN (s : ℂ) := (1+s)⁻¹

def fields (u v w : Variable) : List Mode :=
  let t := ((1/2) : ℂ)
  let d := waveScale t
  [fun s => ⟨d * ordinary t (u s) (v s) (w s),u s,(w s)⁻¹⟩,
   fun s => ⟨-(d * ordinary t (v s) (u s) (w s)),v s,(w s)⁻¹⟩,
   fun s => ⟨d * amplitudeI t (u s) (v s) (w s),innerRoot t (u s) (v s),(w s)⁻¹⟩,
   fun s => ⟨d * amplitudeJ t (u s) (v s) (w s),u s,(outerRoot t (v s) (w s))⁻¹⟩]

def errors (u v w : Variable) : List Mode :=
  let t := ((1/2) : ℂ)
  let a s := innerRoot t (u s) (v s)
  let b s := innerRoot t (v s) (w s)
  let d s := (outerRoot t (v s) (w s))⁻¹
  let i s := waveScale t * amplitudeI t (u s) (v s) (w s)
  let j s := waveScale t * amplitudeJ t (u s) (v s) (w s)
  [fun s => ⟨i s * polePart t (w s) rateN,a s,t*rateP⟩,
   fun s => ⟨-(i s * polePart t (w s) rateP),a s,t*rateN⟩,
   fun s => ⟨j s * polePart t (b s) rateN,t*d s*rateP,d s⟩,
   fun s => ⟨-(j s * polePart t (b s) rateP),t*d s*rateN,d s⟩]

def packets (f : Variable → Variable → Variable → List Mode) :=
  f lineP lineO lineN ++ f lineO lineN lineP ++ f lineN lineP lineO

def leftModes := (packets fields).map (fun u s => (u s).swap)
def fixedPart (r q s : ℂ) :=
  s*s*s * (1/2) * q * (rateP-rateN)⁻¹ * (1+((1/2)*r)⁻¹)

def fixedModes : List Mode :=
  [fun s => ⟨fixedPart rateP rateN s,0,1/2*rateP⟩,
   fun s => ⟨-(fixedPart rateN rateP s),0,1/2*rateN⟩,
   fun s => ⟨s*s*s,0,0⟩]

def rightModes := packets errors ++ fixedModes
def tailModes := rightModes.map (fun u s => (u s).tail)

namespace Match
variable {x y z : GJet} {u v w : Variable} {a : ℂ}

theorem germ (h : Match x u a) : Germ x u := h.trace

theorem bound (h : Match x u a) : ‖u 0‖ = ‖a‖ := by rw [h.at_zero]

theorem hFields (hx : Match x u 1) (hy : Match y v 1) (hz : Match z w 1) :
    List.Forall₂ (Describes 1) (fieldBlock x y z) (fields u v w) := by
  have hw := hz.inv one_ne_zero
  have ho := (hy.hRoots hz).2.inv outer_center_ne
  have hu : ‖u 0‖ ≤ 1 := by rw [hx.at_zero,norm_one]
  have hv : ‖v 0‖ ≤ 1 := by rw [hy.at_zero,norm_one]
  have hd : ‖(w 0)⁻¹‖ ≤ 1 := by rw [hz.at_zero,inv_one,norm_one]
  have hi : ‖innerRoot (1/2) (u 0) (v 0)‖ ≤ 1 := by
    rw [hx.at_zero,hy.at_zero]; linarith [inner_small]
  have hb : ‖(outerRoot (1/2) (v 0) (w 0))⁻¹‖ ≤ 1 := by
    rw [hy.at_zero,hz.at_zero]; exact outer_inverse_small.trans (by norm_num)
  exact .cons ⟨(hScale.mul (hx.hOrd hy hz)).germ,hx.germ,hw.germ,hu,hd⟩
    (.cons ⟨(hScale.mul (hy.hOrd hx hz)).germ.neg,hy.germ,hw.germ,hv,hd⟩
      (.cons ⟨(hScale.mul (hx.hI hy hz)).germ,(hx.hRoots hy).1.germ,hw.germ,hi,hd⟩
        (.cons ⟨(hScale.mul (hx.hJ hy hz)).germ,hx.germ,ho.germ,hu,hb⟩ .nil)))

theorem positiveRate : Match poleP (fun _ => rateP) rateP := by
  have hv : ((1 + GExact.sqrtNeg3) * GExact.rat (1/2)).val = rateP := by
    rw [rateP]; simp; ring
  simpa only [hv] using! const ((1 + GExact.sqrtNeg3) * GExact.rat (1/2))

theorem negativeRate : Match poleN (fun _ => rateN) rateN := by
  have hv : ((1 - GExact.sqrtNeg3) * GExact.rat (1/2)).val = rateN := by
    rw [rateN]; simp; ring
  simpa only [hv] using! const ((1 - GExact.sqrtNeg3) * GExact.rat (1/2))

theorem hPart (h : Match x u a) (ha : runDen ((1/2)*a) ≠ 0)
    {r : ℂ} (k : Match y (fun _ => r) r) :
    Match (part x y) (fun s => polePart (1/2) (u s) r) (polePart (1/2) a r) :=
  ((parameter.mul (h.hD ha)).mul (one.sub ((parameter.mul h).mul k))).div
    (positiveRate.sub negativeRate) rates_ne

end Match
end YoungRuns1a.GJet
