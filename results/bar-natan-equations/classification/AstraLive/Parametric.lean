import AstraLive.Restoration
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

def seed : Fn := fun v => -log (E ((v.1 - v.2)/2))

lemma seed_a : A seed := by
  intro p
  let t : Fn := fun v => (v.1 - v.2)/2
  have ht : AnalyticAt ℝ t p := (analyticAt_fst.sub analyticAt_snd).div_const
  have he := (anaE (t p)).comp (f := t) ht
  exact ((analyticAt_log (Ep (t p))).comp (f := E ∘ t) he).neg

lemma seed_s : Shift seed := by
  intro x y
  change -log (E ((y-x)/2)) = -log (E ((x-y)/2)) + (x-y)/2
  rw [show (y-x)/2 = -((x-y)/2) by ring,log_negE]
  ring

lemma seed_z (x : ℝ) : seed (x,-x) = -log (E x) := by
  change -log (E ((x - -x)/2)) = _
  rw [show (x - -x)/2 = x by ring]

lemma pair_for {F : Fn} (h : Profile F) (K : Fn) (hk : admissible K) :
    ∃! p, solves p ∧ represents K p := by
  let U : Fn := fun v => seed v + (v.1+v.2) * K v
  have hu : A U := fun v => (seed_a v).add ((analyticAt_fst.add analyticAt_snd).mul (hk.1 v))
  have hs : Shift U := by
    intro x y
    change seed (y,x) + (y+x) * K (y,x) = seed (x,y) + (x+y)*K (x,y) + (x-y)/2
    rw [seed_s x y,hk.2 x y]
    ring
  have hz (x : ℝ) : U (x,-x) = -log (E x) := by simp [U,seed_z]
  exact recover h hu hs hz

lemma parameter_for {F : Fn} (h : Profile F) (p : Pair) (hp : solves p) :
    ∃! K, admissible K ∧ represents K p := by
  let g : Fn := fun v => u p v.1 v.2 - seed v
  have hg : A g := fun v => (uA hp.1 hp.2.1 v).sub (seed_a v)
  have hz (x : ℝ) : g (x,-x) = 0 := by simp [g,seed_z,anti_of_solves hp]
  obtain ⟨K,ha,hK⟩ := divide_sum g hg hz
  have he (x y : ℝ) : u p x y - seed (x,y) = (x+y) * K (x,y) := hK x y
  have symm : K = fun v => K (v.2,v.1) := by
    refine sum_cancel ha ha.flip ?_
    intro x y
    change (x+y) * K (x,y) = (x+y) * K (y,x)
    have ht : u p y x = u p x y + (x-y)/2 := ((solves_iff h p).mp hp).2.2.2 x y
    rw [← he,add_comm,← he,ht,seed_s x y]
    ring
  refine ⟨K,⟨⟨ha,fun x y => congrFun symm (x,y)⟩,?_⟩,?_⟩
  · intro x y
    change u p x y = seed (x,y) + (x+y) * K (x,y)
    linarith only [he x y]
  · intro L hl
    apply sum_cancel hl.1.1 ha
    intro x y
    have hh : u p x y = seed (x,y) + (x+y) * L (x,y) := hl.2 x y
    linarith only [hh,he x y]

end
end BarNatan.AnalyticPair
