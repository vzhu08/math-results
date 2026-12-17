import AstraLive.Curve
import AstraLive.Counts
import AstraLive.Ang

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

def chi (f : E × Bool ≃ Port V r) (s : ℝ) :=
  Z f localProb (D (s / (r*Fintype.card V)))

def chi₁ (f : E × Bool ≃ Port V r) (s : ℝ) :=
  ∑ u, mass f (D 0) u * avg bias u * exp (s * avg bias u)

def chi₂ (f : E × Bool ≃ Port V r) (s : ℝ) :=
  ∑ u, mass f (D 0) u * avg bias u * avg bias u * exp (s * avg bias u)

theorem pair_diff (f : E × Bool ≃ Port V r) (s : ℝ) :
    HasDerivAt (chi f) (chi₁ f s) s ∧ HasDerivAt (chi₁ f) (chi₂ f s) s := by
  have e : chi f = (fun s => ∑ u, mass f (D 0) u * exp (s * avg bias u)) :=
    funext fun s => (mgf_D f s).symm
  rw [e]
  exact ⟨moments _ _ s, moments (fun u => mass f (D 0) u * avg bias u) (avg bias) s⟩

theorem first_sum (f : E × Bool ≃ Port V r) (s : ℝ) :
    (∑ u, mass f (D (s/(r*Fintype.card V))) u * avg bias u ^ 2) = chi₂ f s := by
  let m := (r:ℝ)*Fintype.card V
  let p := mass f (D (s/m))
  let X := avg (V := V) (r := r) bias
  have e : (fun t => ∑ u, p u * exp (t*X u)) = fun t => chi f (s+t) := by
    funext t
    unfold p X
    rw [massSum,← tilt,push]
    have h : t / Fintype.card V / (2*r) = t/m/2 := by unfold m; ring
    rw [h,show D (s/m) = kernel (exp (s/m)) 0 (exp (-(s/m))) from rfl,scale]
    change Z f _ _ = Z f _ (D ((s+t)/m))
    rw [← exp_add,← exp_add,D,add_div,neg_add]
  have d : (fun t => ∑ u, p u * X u * exp (t*X u)) = fun t => chi₁ f (s+t) := by
    funext t
    have h := moments p X t
    rw [e] at h
    simpa using h.unique (((pair_diff f (s+t)).1).comp t ((hasDerivAt_id' t).const_add s))
  have h := moments (fun u => p u * X u) X 0
  rw [d] at h
  simpa [p,X,m,mul_assoc,← sq] using
    h.unique (((pair_diff f (s+0)).2).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add s))

theorem second_sum (f : E × Bool ≃ Port V r) (s : ℝ)
    (hs : 0 < s) (hm : 0 < (r:ℝ)*Fintype.card V) :
    let m := (r:ℝ)*Fintype.card V
    (∑ u, mass f (B (s/m)) u * avg bias u ^ 2) =
      chi₁ f s * (cosh (s/m) / (m*sinh (s/m))) := by
  intro m
  apply transferred _ _ m s hm hs (chi f) (chi₁ f) (chi₂ f)
    (fun t => (pair_diff f t).1) (fun t => (pair_diff f t).2)
  intro t
  rw [mgf_B]
  change Z f localProb (kernel (cosh (s/m)*exp (t/m)) _ (cosh (s/m)*exp (-(t/m)))) =
    Z f localProb (D (m * arcosh (cosh (s/m)*cosh (t/m))/m))
  rw [mul_div_cancel_left₀ _ hm.ne',diagonalize f _ _ (div_pos hs hm)]



end PortField
end
