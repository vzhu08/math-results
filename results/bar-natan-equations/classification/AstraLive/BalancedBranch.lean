import AstraLive.BalancedRoot
namespace BarNatan.AnalyticPair
noncomputable section
open Real Filter Topology

variable {F : Fn} {p : Pair}

lemma swap (h : Profile F) (hp : solves p) (x y : ℝ) :
    u p y x = u p x y + (x-y)/2 :=
  ((solves_iff h p).mp hp).2.2.2 x y

lemma balance_iff_sum (h : Profile F) (hp : solves p) :
    balanced p ↔ ∀ x y, q p x y + q p y x = 1 := by
  have key (x y : ℝ) : (x+y) * (p.2 (x,y) - p.1 (y,x) - 1/2) =
      x * (q p x y + q p y x - 1) := by
    linear_combination hx p x y - fx p y x - swap h hp x y
  constructor
  · intro hb x y
    have he := key x y
    have he' := key y x
    rw [hb x y] at he
    rw [hb y x] at he'
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · subst x
        subst y
        unfold q
        rw [hb 0 0]
        ring
      apply mul_left_cancel₀ hy
      linarith only [he']
    apply mul_left_cancel₀ hx
    linarith only [he]
  · intro he
    have hh : A fun v => p.1 (v.2,v.1) + 1/2 := fun v => (hp.1.flip v).add analyticAt_const
    have ee := sum_cancel hp.2.1 hh (by
      intro x y
      change (x+y) * p.2 (x,y) = (x+y) * (p.1 (y,x) + 1/2)
      have hz := key x y
      rw [he x y] at hz
      linarith only [hz])
    exact fun x y => congrFun ee (x,y)

lemma balance_iff_root (h : Profile F) (hp : solves p) :
    balanced p ↔ ∀ x y, IsRoot F x y (u p x y) := by
  rw [balance_iff_sum h hp]
  have he := ((solves_iff h p).mp hp).2.2.1
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [he x y,he y x,swap h hp x y]
  rfl

lemma unique_balanced (h : Profile F) : ∃! p, solves p ∧ balanced p := by
  obtain ⟨U,ha,hs,hz,he⟩ := analytic_root h
  obtain ⟨p,⟨hp,hu⟩,uniq⟩ := recover h ha hs hz
  refine ⟨p,⟨hp,(balance_iff_root h hp).mpr (fun x y => by rw [hu]; exact he x y)⟩,?_⟩
  rintro r ⟨hr,hb⟩
  apply uniq
  exact ⟨hr,fun x y => (unique_root h x y).unique ((balance_iff_root h hr).mp hb x y) (he x y)⟩

lemma reflected (h : Profile F) (hp : solves p) (hb : balanced p) (x y : ℝ) :
    u p (-x) (-y) = u p y x ∧ q p (-x) (-y) = q p y x := by
  have he := (balance_iff_root h hp).mp hb
  have ht := (unique_root h (-x) (-y)).unique (he (-x) (-y)) (root_neg h (he y x))
  have hq := ((solves_iff h p).mp hp).2.2.1
  exact ⟨ht,by rw [hq,hq,h.neg,ht]⟩

end
end BarNatan.AnalyticPair
