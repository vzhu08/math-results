import AstraLive.Equations
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

lemma divide_sum (g : Fn) (hg : A g) (hz : ∀ x, g (x,-x) = 0) :
    ∃ f : Fn, A f ∧ ∀ x y, g (x,y) = (x+y) * f (x,y) := by
  let j : Fn := fun p => g (p.1,p.2-p.1)
  have hj : A j := fun p => (hg (p.1,p.2-p.1)).comp₂ analyticAt_fst
    (analyticAt_snd.sub analyticAt_fst)
  have h0 (x : ℝ) : j (x,0) = 0 := by simpa [j] using hz x
  obtain ⟨f,hf,he⟩ := plane_divide j hj h0
  refine ⟨fun p => f (p.1,p.1+p.2),fun p => (hf _).comp₂ analyticAt_fst
    (analyticAt_fst.add analyticAt_snd),?_⟩
  intro x y
  simpa only [j,add_sub_cancel_left] using he x (x+y)

lemma anti_factor {F : Fn} (h : Profile F) (x z : ℝ) (hz : z = -log (E x)) :
    x * (F (x,-x) * D z) = -z := by
  have he := D_rule z
  rw [show exp (-z) = E x by rw [hz,neg_neg,exp_log (Ep _)]] at he
  rw [← mul_assoc, h.anti]
  linarith

def Realizes (U : Fn) (p : Pair) := ∀ x y, u p x y = U (x,y)

lemma same_pair {F U : Fn} (h : Profile F) {p r : Pair}
    (hp : solves p) (hr : solves r) (ep : Realizes U p) (er : Realizes U r) : p = r := by
  have he (x y : ℝ) : q p x y = q r x y := by
    rw [((solves_iff h p).mp hp).2.2.1, ((solves_iff h r).mp hr).2.2.1,ep,er]
  apply Prod.ext
  · apply sum_cancel hp.1 hr.1
    intro x y
    rw [fx,fx,he,ep,er]
  · apply sum_cancel hp.2.1 hr.2.1
    intro x y
    rw [hx,hx,he,ep,er]

lemma recover {F U : Fn} (h : Profile F) (ha : A U) (hs : Shift U)
    (hz : ∀ x, U (x,-x) = -log (E x)) : ∃! p, solves p ∧ Realizes U p := by
  let Q : Fn := fun v => F v * D (U v)
  have hQ : A Q := fun p => (h.1 p).mul ((anaD (U p)).comp (ha p))
  let g : Fn := fun v => U v - v.2 * Q v
  have hg : A g := fun p => (ha p).sub (analyticAt_snd.mul (hQ p))
  have h0 (x : ℝ) : g (x,-x) = 0 := by
    change U (x,-x) - -x * Q (x,-x) = 0
    rw [neg_mul,show x * Q (x,-x) = -U (x,-x) from anti_factor h _ _ (hz _)]
    ring
  obtain ⟨f,hf,he⟩ := divide_sum g hg h0
  let p : Pair := (f,fun v => f v + Q v)
  have hu : Realizes U p := by
    intro x y
    have e : U (x,y) - y * Q (x,y) = (x+y) * f (x,y) := he x y
    change x * f (x,y) + y * (f (x,y) + Q (x,y)) = U (x,y)
    linarith
  have hp : solves p := by
    refine (solves_iff h p).mpr ⟨hf,fun v => (hf v).add (hQ v),?_,?_⟩
    · intro x y
      rw [hu]
      exact add_sub_cancel_left (f (x,y)) (Q (x,y))
    · intro x y
      change u p y x = u p x y + (x-y)/2
      rw [hu,hu,hs]
  exact ⟨p,⟨hp,hu⟩,fun _ hr => same_pair h hr.1 hp hr.2 hu⟩

end
end BarNatan.AnalyticPair
