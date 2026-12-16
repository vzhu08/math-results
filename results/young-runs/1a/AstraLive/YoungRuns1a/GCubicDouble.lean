import AstraLive.YoungRuns1a.GCubicFamily
import AstraLive.YoungRuns1a.CornerLimit

/-! The two independent cubic extractions can be taken in order.
No joint convergence of a divided difference is needed. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open Cubic Filter Topology

def Double (p : PairJet) (f : ℂ → ℂ → ℂ) : Prop :=
  ∃ r : ℂ → Cubic ℂ, Family p r ∧ ∀ᶠ x in 𝓝 0, (r x).Tracks (f x)

namespace Double
variable {p q : PairJet} {f g : ℂ → ℂ → ℂ}

theorem outer {a : GJet} {u : ℂ → ℂ} (h : Germ a u) :
    Double (scalar a) (fun x _ => u x) :=
  ⟨_,Family.outer h,Eventually.of_forall fun _ => Tracks.const _⟩

theorem inner {a : GJet} {u : ℂ → ℂ} (h : Germ a u) :
    Double (a.map scalar) (fun _ y => u y) :=
  ⟨_,Family.inner a,Eventually.of_forall fun _ => h⟩

theorem one : Double 1 (fun _ _ => 1) := outer Germ.one
theorem zero : Double 0 (fun _ _ => 0) := outer Germ.zero

theorem add (hf : Double p f) (hg : Double q g) :
    Double (p+q) (fun x y => f x y + g x y) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  exact ⟨_,hr.add hs,(hf.and hg).mono fun _ h => h.1.add h.2⟩

theorem sub (hf : Double p f) (hg : Double q g) :
    Double (p-q) (fun x y => f x y - g x y) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  exact ⟨_,hr.sub hs,(hf.and hg).mono fun _ h => h.1.sub h.2⟩

theorem mul (hf : Double p f) (hg : Double q g) :
    Double (p*q) (fun x y => f x y * g x y) := by
  obtain ⟨r,hr,hf⟩ := hf
  obtain ⟨s,hs,hg⟩ := hg
  exact ⟨_,hr.mul hs,(hf.and hg).mono fun _ h => h.1.mul h.2⟩

theorem inv (hf : Double p f) (h : f 0 0 ≠ 0) :
    Double p⁻¹ (fun x y => (f x y)⁻¹) := by
  obtain ⟨r,hr,hf⟩ := hf
  have hn : (r 0).a ≠ 0 := by rw [← hf.self_of_nhds.value]; exact h
  refine ⟨_,hr.inv hn,?_⟩
  filter_upwards [hf,(Tracks.cont hr.a).eventually_ne hn] with x hx hn
  exact hx.inv hn

theorem value {v : ℂ} {G : ℝ → ℂ} (hf : Double p f)
    (hi : ∀ᶠ x in 𝓝[≠] (0:ℝ), Tendsto
      (fun y => (offset y ^ 3)⁻¹ * f (offset x) (offset y)) (𝓝[≠] 0) (𝓝 (G x)))
    (ho : Tendsto (fun x => (offset x ^ 3)⁻¹ * G x) (𝓝[≠] 0) (𝓝 v)) :
    p.d.d.val = v := by
  obtain ⟨r,hr,hf⟩ := hf
  apply Cubic.Tracks.limit hr.d offset_limit offset_ne ho
  filter_upwards [hi,offset_limit.eventually hf,offset_ne] with x hi hx hn
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hn)]
  symm
  apply hx.limit offset_limit offset_ne hi
  filter_upwards [offset_ne] with y hy
  exact mul_inv_cancel_left₀ (pow_ne_zero _ hy) _

end Double
end YoungRuns1a.GJet
