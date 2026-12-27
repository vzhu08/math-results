import AstraLive.BalancedBranch
import AstraLive.ParityTest
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

variable {F : Fn} {p : Pair}

lemma balanced_parity (h : Profile F) (hp : solves p) (hb : balanced p) :
    parity p.1 ∧ parity p.2 := by
  have hf : A fun v => p.1 (-v.1,-v.2) := fun v => (hp.1 _).comp₂
    analyticAt_fst.neg analyticAt_snd.neg
  have hh : A fun v => -p.2 (v.2,v.1) := fun v => (hp.2.1.flip v).neg
  have hr := sum_cancel hf hh (by
    intro x y
    change (x+y) * p.1 (-x,-y) = (x+y) * -p.2 (y,x)
    have e := fx p (-x) (-y)
    rw [(reflected h hp hb x y).1,(reflected h hp hb x y).2] at e
    linarith only [e,hx p y x])
  have hn (x y : ℝ) : p.1 (-x,-y) = -p.2 (y,x) := congrFun hr (x,y)
  have ho := hn 0 0
  rw [neg_zero] at ho
  have ha : parity p.1 := by
    intro x y
    linarith only [ho,hb 0 0,hb y x,hn x y]
  refine ⟨ha,?_⟩
  intro x y
  rw [hb,hb,hb]
  linarith only [ha y x]

lemma parity_balanced (h : Profile F) (hp : solves p) (hf : parity p.1) (hh : parity p.2) :
    balanced p := by
  have hq := ((solves_iff h p).mp hp).2.2.1
  have hz : q p 0 0 = 1/2 := by
    rw [hq,h.zero]
    simp [D,u]
  have hn (x y : ℝ) : q p x y + q p (-x) (-y) = 1 := by
    unfold q at hz ⊢
    linarith only [hf x y,hh x y,hz]
  let c : ℝ := 2 * p.1 (0,0) + 1/2
  have hu (x y : ℝ) : u p (-x) (-y) = u p y x - c * (x+y) := by
    rw [swap h hp x y]
    unfold u c
    unfold q at hz
    linear_combination -x * hf x y - y * hh x y - 2*y * hz
  have he (x y : ℝ) :
      F (x,y) * D (u p x y) + F (y,x) * D (u p y x - c * (x+y)) = 1 := by
    have ht := hn x y
    rw [hq,hq,h.neg,hu] at ht
    exact ht
  have hc : c = 0 := by
    refine parity_test h (uA hp.1 hp.2.1) (anti_of_solves hp 16) c ?_
    intro x y
    have ht := he x y
    have ht' := he y x
    rw [swap h hp x y] at ht
    rw [swap h hp x y, add_comm y x] at ht'
    dsimp only
    linarith only [ht,ht']
  apply (balance_iff_sum h hp).mpr
  intro x y
  rw [hq,hq]
  simpa only [hc,zero_mul,sub_zero] using he x y

end
end BarNatan.AnalyticPair
