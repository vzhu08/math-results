import AstraLive.HProductExpansion
import AstraLive.PeerBandEntry

/-! The four Fourier coefficients share a single small box and disk.
The wall product on the physical ray (x,-x) in radians is x³/(2π)³
in the integration coordinates. -/
noncomputable section
namespace YoungRuns1b
open YoungRuns1a Filter Topology

/-- All analytic choices are simultaneous and do not depend on a
recurrence or the corner calculation. -/
structure Setup where
  ρ : ℝ
  a : ℝ
  H : Factors a
  N : Normalizer a
  disk : Disk ρ a
  box : Box a
  tiny : Tiny (residualColumns a 0)
  germ : InteriorGerm a

theorem setup_exists : Nonempty Setup := by
  obtain ⟨ρ,hρ⟩ := disk_small
  obtain ⟨a,ha,hb,⟨H⟩,⟨N⟩,ht,hi⟩ :=
    (hρ.and (box_small.and (factors_small.and
      (normalization.and (tiny_residual.and germ_small))))).exists
  exact ⟨ρ,a,H,N,ha,hb,ht,hi⟩

def source : rapidSpace := ⟨mass,delta_rapid 0⟩

def cubicRate : ℂ := -Complex.I * (radians : ℂ)^3

theorem cubicRate_ne : cubicRate ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
  (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr radians_pos.ne'))

namespace Setup
variable (S : Setup)

def e : rapidSpace :=
  ⟨cubicRate⁻¹ • damp (S.H.tail 0),rapidSpace.smul_mem _ (damp_rapid _)⟩

def p (x : rapidSpace) := cubicRate⁻¹ * S.H.left x 0

theorem data (hin : S.H.right source 0 ≠ 0) :
    ∃ D : YoungRuns.WaveData ↥rapidSpace, D.RankOne ∧
      D.Positive rapidSpace.subtype (candidate S.a) ∧ D.o = source ∧ D.e = S.e ∧ D.h = S.p := by
  choose A B he h₀ hb hb₃ using product_expansion S.H S.N S.disk S.box S.tiny S.germ
  choose P Q hp hq hq₃ using S.H.expansion S.disk S.germ
  let D : YoungRuns.WaveData ↥rapidSpace :=
    ⟨fun i y => A y i,fun i y => B y i,fun i x y => P x y i,fun i x y => Q x y i,
      source,S.e,S.p,(logConstant S.ρ : ℂ) * cubicRate,fun y => S.H.right y 0⟩
  refine ⟨D,?_,⟨hp,he⟩,rfl,rfl,rfl⟩
  refine ⟨?_,fun i y hi => hb y i hi,fun i x y hi => hq x y i hi,?_,?_,?_,hin⟩
  · change Function.Bijective (fun y => A y 0)
    rw [funext h₀]
    exact S.N.Q.bijective
  · intro y
    apply Subtype.ext
    change (B y 3).val = (((logConstant S.ρ : ℂ) * cubicRate * S.H.right y 0) • S.e).val
    rw [hb₃,Submodule.coe_smul_of_tower]
    change _ = _ • (cubicRate⁻¹ • damp (S.H.tail 0))
    rw [← mul_smul]
    congr 1
    field_simp [cubicRate_ne]
  · intro x y
    change Q x y 3 = S.p x * ((logConstant S.ρ : ℂ) * cubicRate * S.H.right y 0)
    rw [hq₃,p]
    field_simp [cubicRate_ne]
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (logConstant_pos S.disk.radius).ne') cubicRate_ne

end Setup
end YoungRuns1b
