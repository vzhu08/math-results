import AstraLive.AffineEuler
import AstraLive.AnalyticEulerProof
import AstraLive.AngularBulk
import AstraLive.AngularFormula
import AstraLive.AngularSmooth
import AstraLive.CoerciveInverse
import AstraLive.CriticalSeries
import AstraLive.CubicDivision
import AstraLive.CubicDouble
import AstraLive.CubicFamily
import AstraLive.CubicLimit
import AstraLive.CubicTrace
import AstraLive.EulerDisk
import AstraLive.EvenExpansion
import AstraLive.EvenRadial
import AstraLive.ExpansionLift
import AstraLive.FallingAction
import AstraLive.HAmplitude
import AstraLive.HBulk
import AstraLive.HBulkSound
import AstraLive.HBulkTransport
import AstraLive.HCoercivity
import AstraLive.HConclusion
import AstraLive.HCornerValues
import AstraLive.HCutProfiles
import AstraLive.HDefectExpansion
import AstraLive.HDetection
import AstraLive.HExact
import AstraLive.HExactTwo
import AstraLive.HExactValue
import AstraLive.HFactors
import AstraLive.HFourierBase
import AstraLive.HFourierLift
import AstraLive.HGeometricSum
import AstraLive.HJetCertificate
import AstraLive.HJetFormula
import AstraLive.HJetNormal
import AstraLive.HJetOrigin
import AstraLive.HJetPair
import AstraLive.HJetReflect
import AstraLive.HJetTerms
import AstraLive.HJetTracks
import AstraLive.HKernelDecay
import AstraLive.HMixed
import AstraLive.HModeValues
import AstraLive.HNormalizer
import AstraLive.HOriginLimit
import AstraLive.HPairExact
import AstraLive.HPairRows
import AstraLive.HPairedExpansion
import AstraLive.HPhysicalErrors
import AstraLive.HPhysicalTerms
import AstraLive.HPositiveData
import AstraLive.HPositiveEnergy
import AstraLive.HPositiveWave
import AstraLive.HProductExpansion
import AstraLive.HProfileDecay
import AstraLive.HProfiles
import AstraLive.HRay
import AstraLive.HRegularWave
import AstraLive.HRegularWaves
import AstraLive.HResidualColumns
import AstraLive.HSetup
import AstraLive.HSingularChart
import AstraLive.HSingularKernel
import AstraLive.HSmoothKernel
import AstraLive.HSubcriticalGap
import AstraLive.HSymbolGap
import AstraLive.HTailExact
import AstraLive.HTailLimit
import AstraLive.HTailReal
import AstraLive.HTailRows
import AstraLive.HThrough
import AstraLive.HTimeProfiles
import AstraLive.HWaveDecay
import AstraLive.HWavePairing
import AstraLive.HWeightedLimit
import AstraLive.HilbertSingle
import AstraLive.InverseObstruction
import AstraLive.KauersZeilberger1bAnalytic
import AstraLive.KauersZeilberger1bReduction
import AstraLive.LatticeGeometric
import AstraLive.LocalEulerProof
import AstraLive.LogExpansionUniqueness
import AstraLive.LogRemainder
import AstraLive.MellinBoundary
import AstraLive.MellinExpansion
import AstraLive.MellinOrder
import AstraLive.MellinParity
import AstraLive.OddAngularMass
import AstraLive.OddAngularSymbol
import AstraLive.OddAtCenter
import AstraLive.OddBanachWalk
import AstraLive.OddBilateral
import AstraLive.OddBoundary
import AstraLive.OddChartReduction
import AstraLive.OddCompression
import AstraLive.OddCornerEnergy
import AstraLive.OddDecay
import AstraLive.OddDiagonal
import AstraLive.OddErrorRegular
import AstraLive.OddGradedWalk
import AstraLive.OddIsometricGap
import AstraLive.OddLiftedError
import AstraLive.OddOrigin
import AstraLive.OddParametrix
import AstraLive.OddPlaneWave
import AstraLive.OddPointKernel
import AstraLive.OddPolarGap
import AstraLive.OddPolarSymbol
import AstraLive.OddPolarWave
import AstraLive.OddPoles
import AstraLive.OddQuadrantGap
import AstraLive.OddQuadrantShift
import AstraLive.OddQuadratic
import AstraLive.OddReflection
import AstraLive.OddResolvent
import AstraLive.OddResponse
import AstraLive.OddRootValues
import AstraLive.OddRunBounds
import AstraLive.OddRunCornerProof
import AstraLive.OddRunEulerProof
import AstraLive.OddRunKernelProof
import AstraLive.OddRunParity
import AstraLive.OddRunRadial
import AstraLive.OddRunSymbolProof
import AstraLive.OddRunTableauxProof
import AstraLive.OddRunWalkProof
import AstraLive.OddTranspose
import AstraLive.OddTwoWalls
import AstraLive.OddUniformDecay
import AstraLive.OddWallExtension
import AstraLive.OddWallSeries
import AstraLive.OddWaveAngles
import AstraLive.OddWaveCriterion
import AstraLive.OddWaveLimit
import AstraLive.OddWaveReduction
import AstraLive.OddWaveRoots
import AstraLive.ParametrixEstimates
import AstraLive.PolarSplit
import AstraLive.RadialLog
import AstraLive.RadialParity
import AstraLive.ScaledLogRemainder
import AstraLive.SingleRecursion
import AstraLive.SmoothAlternant
import AstraLive.SmoothDivision
import AstraLive.SmoothInverse
import AstraLive.TriangularInversion
import AstraLive.TriangularSeries
import AstraLive.WaveCharts
import AstraLive.WaveNormalization
import AstraLive.WeakEuler
import AstraLive.WeakEulerTransfer
import AstraLive.WeakLogAlgebra
import AstraLive.WeakLogSeries
import AstraLive.Leading
import AstraLive.Solution
import AstraLive.PeerDefinitions
import AstraLive.PeerTorus
import AstraLive.PeerQuadrantShift
import AstraLive.PeerWalkKernel
import AstraLive.PeerShiftKernel
import AstraLive.PeerTableaux
import AstraLive.PeerWalks
import AstraLive.PeerBilateral
import AstraLive.PeerWeights
import AstraLive.PeerOrbit
import AstraLive.PeerParseval
import AstraLive.PeerFiniteTransform
import AstraLive.PeerCompression
import AstraLive.PeerIsometricGap
import AstraLive.PeerLocalModelDefinition
import AstraLive.PeerRunDefinitions
import AstraLive.PeerRuns
import AstraLive.PeerGradedWalk
import AstraLive.PeerWalkBounds
import AstraLive.PeerTransfer
import AstraLive.PeerBanachWalk
import AstraLive.PeerRunExcursions
import AstraLive.PeerEuler
import AstraLive.PeerConjecture
import AstraLive.PeerOriginSeries
import AstraLive.PeerQuadrantGap
import AstraLive.PeerFourierEnergy
import AstraLive.PeerFlip
import AstraLive.PeerTranspose
import AstraLive.PeerBilinear
import AstraLive.PeerProjected
import AstraLive.PeerCapture
import AstraLive.PeerColumns
import AstraLive.PeerSlices
import AstraLive.PeerFill
import AstraLive.PeerDiagonalBound
import AstraLive.PeerCommutator
import AstraLive.PeerCoerciveInverse
import AstraLive.PeerWeightedInverse
import AstraLive.PeerMoments
import AstraLive.PeerSignal
import AstraLive.PeerSignalPower
import AstraLive.PeerSpectralOperator
import AstraLive.PeerColumnForms
import AstraLive.PeerKernelDefinition
import AstraLive.PeerWallSeries
import AstraLive.PeerPointKernel
import AstraLive.PeerKernelDecay
import AstraLive.PeerCoercivity
import AstraLive.PeerBands
import AstraLive.PeerReflection
import AstraLive.PeerPlaneWave
import AstraLive.PeerWaveRoots
import AstraLive.PeerResponse
import AstraLive.PeerTwoWalls
import AstraLive.PeerRootValues
import AstraLive.PeerWaveLimit
import AstraLive.PeerDecay
import AstraLive.PeerUniformDecay
import AstraLive.PeerAngles
import AstraLive.PeerProfiles
import AstraLive.PeerAtCenter
import AstraLive.PeerAmplitude
import AstraLive.PeerCutoff
import AstraLive.PeerCutProfiles
import AstraLive.PeerMixed
import AstraLive.PeerTestFunction
import AstraLive.PeerParts
import AstraLive.PeerModalDecay
import AstraLive.PeerProductBounds
import AstraLive.PeerSmoothPowers
import AstraLive.PeerSmoothNear
import AstraLive.PeerBandEntry
import AstraLive.PeerLifted
import AstraLive.PeerGeometricQ
import AstraLive.PeerSmoothResidual
import AstraLive.PeerCollisions
import AstraLive.PeerTilted
import AstraLive.PeerWallDivision
import AstraLive.PeerKernel
import AstraLive.PeerSubcritical
import AstraLive.PeerBoundary
import AstraLive.PeerCornerValues
import AstraLive.PeerCornerEnergy
import AstraLive.PeerApproach
import AstraLive.PeerSymbolGap
import AstraLive.PeerResidualColumns
import AstraLive.PeerProfileDecay
import AstraLive.PeerWaveDecay
import AstraLive.PeerSmoothing
import AstraLive.PeerTimeTest
import AstraLive.PeerTimeDecay
import AstraLive.PeerTimeDeriv
import AstraLive.PeerTimeBand
import AstraLive.PeerNormalizer
import AstraLive.PeerThrough
import AstraLive.PeerPositiveWave
import AstraLive.PeerWavePairing
import AstraLive.PeerSmoothFamily
import AstraLive.PeerRegularWaves
import AstraLive.PeerFactors
import AstraLive.PeerAngularSymbol
import AstraLive.PeerQuadraticG
import AstraLive.PeerEllipse
import AstraLive.PeerPolarChange
import AstraLive.PeerPolarSymbol
import AstraLive.PeerPolarGap
import AstraLive.PeerSingularKernel
import AstraLive.PeerSingularChart
import AstraLive.PeerPairedExpansion
import AstraLive.PeerRegularPart
import AstraLive.PeerHeavyShift
import AstraLive.PeerSmoothKernel
import AstraLive.PeerDamping

namespace YoungRuns

open Filter Topology

example : Conjecture1b := conjecture1b

example : ¬ ∃ (N r : ℕ) (p : ℕ → Polynomial ℂ),
    (∃ i ≤ r, p i ≠ 0) ∧
    ∀ n ≥ N, ∑ i ∈ Finset.range (r + 1),
      (p i).eval (n : ℂ) * (Fintype.card (OddTableau (n + i)) : ℂ) = 0 :=
  conjecture1b

example (n : ℕ) : OddTableau n =
    { e : (Fin 3 × Fin n) ≃ Fin (3*n) //
      (∀ r, StrictMono fun c => e (r, c)) ∧
      (∀ c, StrictMono fun r => e (r, c)) ∧
      ∀ (r : Fin 3) (s k : ℕ), (0 < k ∧ s + k ≤ 3*n ∧
        (∀ i : Fin (3*n), s ≤ i.val → i.val < s+k → (e.symm i).1 = r) ∧
        (∀ i : Fin (3*n), i.val + 1 = s → ¬ (e.symm i).1 = r) ∧
        (∀ i : Fin (3*n), i.val = s+k → ¬ (e.symm i).1 = r)) → Odd k } := rfl

example : Tendsto (fun x : ℝ => (x^3)⁻¹ •
    wave (((Real.sqrt 2 - 1 : ℝ) : ℂ)) (phase x) 1 (phase (-x)) 0 0)
    (𝓝[≠] 0) (𝓝 (-Complex.I * cornerOriginH)) := by
  simpa only [chartWave, chartT, chartX, chartY, chartZ, sub_zero, phase_zero,
    criticalH] using h_origin_limit

example : ∃ F, WallZeros F ∧ ∀ᶠ p in 𝓝 0,
    ∀ i j : ℕ, (F p : Lattice).val (i,j) = (6/5 : ℂ)^(i+j) * chartError p i j := by
  obtain ⟨F,hF,h⟩ := residual_wall_extension (d := 6/5) (by norm_num)
  exact ⟨F,hF,h.mono (fun _ hp => hp.inside)⟩

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {D : WaveData V} {embed : V →ₗ[ℂ] Lattice} {K : ℝ → V → Lattice}
    (r : D.RankOne) (h : D.Estimates embed (latticeTest embed) localKernelH K)
    (c : HCorner D embed) :
    ¬ EventuallyPRecursive (fun n => (H n : ℂ)) :=
  conjecture1b_of_wave_data r h c

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {embed : V →ₗ[ℂ] Lattice} {K : ℝ → V → Lattice} {o e : V} {h : V → ℂ}
    (ch : WaveCharts embed (latticeTest embed) localKernelH K o e h)
    (hm : embed o = mass) (ho : h o = (cornerOriginH : ℂ))
    (hg : h e = (cornerPairingH : ℂ))
    (ht : ∃ b, embed e = tailDifference b ∧ ‖b‖^2 ≤ cornerTailSqH) :
    ¬ EventuallyPRecursive (fun n => (H n : ℂ)) :=
  conjecture1b_of_charts ch hm ho hg ht

example {V : Type} [AddCommGroup V] [Module ℂ V] {embed : V →ₗ[ℂ] Lattice} {o e : V}
    (M : HWaveModel embed o e) :
    ¬ EventuallyPRecursive (fun n => (H n : ℂ)) :=
  conjecture1b_of_polar_waves M

example {t : ℂ} (ht : ‖t‖ < Real.sqrt 2 - 1) :
    HasSum (fun n : ℕ => (H n : ℂ) * t ^ (3*n))
      ((Ring.inverse (1 - ∑ i : Row, oddRunWeight (t • translate (direction i))) mass).val 0) :=
  H_tableau_resolvent ht

example {V : Type} [AddCommGroup V] [Module ℂ V] (D : LogObstruction.Expansion ℂ V)
    {Q : ℕ → Polynomial ℂ} (hQ : ∀ n j, (Q n).coeff j = LogObstruction.scalar D n j)
    (h : HasLogExpansion originH Q) :
    ¬ EventuallyPRecursive (fun n => (H n : ℂ)) :=
  conjecture1b_of_resolvent_expansion D (funext fun n => funext (hQ n)) h

end YoungRuns
