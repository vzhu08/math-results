import AstraLive.BlockModel
import AstraLive.Allocation
import AstraLive.Select

open Finset
namespace ReadK
variable {J K A I : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype A] [Fintype I]

private theorem avg_order (μ : Law J A) {f g : (J → A) → ℝ}
    (h : ∀ x, f x ≤ g x) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (Steps.weight_nn μ x)

private theorem avg_scale (μ : Law J A) (c : ℝ) (f : (J → A) → ℝ) :
    μ.avg (fun x => c * f x) = c * μ.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem avg_plus (μ : Law J A) (f g : (J → A) → ℝ) :
    μ.avg (fun x => f x + g x) = μ.avg f + μ.avg g := by
  simp only [Law.avg,mul_add,sum_add_distrib]

private theorem avg_labels (μ : Law J A) (b : I → (J → A) → ℝ) :
    μ.avg (fun x => ∑ i, b i x) = ∑ i, μ.avg (b i) := by
  simp only [Law.avg,mul_sum]
  rw [sum_comm]

private theorem q_nonneg (r : Block J K A I) (i : I) (x : J → A) : 0 ≤ r.q i x := by
  unfold Block.q
  apply sum_nonneg
  intro y _
  apply mul_nonneg (Steps.weight_nn r.ν y)
  rcases r.hi i x y with h | h <;> simp [h]

/-- In a rare section the mean and energy are equal and both bounded by δ. -/
private theorem rare_bound (r : Block J K A I) (δ : ℝ) (hd : 0 ≤ δ)
    (i : I) (x : J → A) :
    r.ν.energy (r.rare δ i x) = r.ν.avg (r.rare δ i x) ∧
    r.ν.energy (r.rare δ i x) ≤ r.q i x ∧ r.ν.energy (r.rare δ i x) ≤ δ := by
  have he : r.ν.energy (r.rare δ i x) = r.ν.avg (r.rare δ i x) := by
    unfold Law.energy
    congr 1
    funext y
    rcases r.hi i x y with h | h <;> simp [Block.rare,h]
  refine ⟨he,?_⟩
  rw [he]
  by_cases h : r.q i x ≤ δ
  · have h' : r.rare δ i x = r.f i x := by funext y; simp [Block.rare,h]
    rw [h']
    exact ⟨le_rfl,h⟩
  · have h' : r.rare δ i x = fun _ => 0 := by funext y; simp [Block.rare,h]
    rw [h',ProductAux.const]
    exact ⟨q_nonneg r i x,hd⟩

theorem adaptive (r : Block J K A I) (k : ℕ)
    (hk : ∀ j, (users r.B j).card ≤ k) (hk' : ∀ j, (users r.D j).card ≤ k)
    (α δ τ M : ℝ) (ha : 0 ≤ α) (had : α < δ) (hdt : δ < τ) (ht : τ < 1)
    (hm : ∀ i, r.μ.avg (r.q i) ≤ α) (hM : (∑ i, r.μ.avg (r.q i)) ≤ M) :
    r.μ.avg (fun x => ∑ i, r.ν.energy (r.ν.proj (r.used τ x) (r.rare δ i x))) ≤
      M * (δ + k*α/τ + k*Real.sqrt (δ/τ)) := by
  classical
  have hd := ha.trans had.le
  have ht0 := lt_of_le_of_lt hd hdt
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hM0 : 0 ≤ M := le_trans (sum_nonneg fun i _ =>
    sum_nonneg fun x _ => mul_nonneg (Steps.weight_nn r.μ x) (q_nonneg r i x)) hM
  let a := fun i x => if τ ≤ r.q i x then (1:ℝ) else 0
  have hai (j : I) (x : J → A) : a j x = 0 ∨ a j x = 1 := by
    unfold a
    split <;> simp
  have hprob (j : I) : r.μ.avg (a j) ≤ r.μ.avg (r.q j) / τ := by
    rw [le_div_iff₀' ht0,← avg_scale]
    apply avg_order
    intro x
    by_cases h : τ ≤ r.q j x
    · simp [a,h]
    · simpa [a,h] using q_nonneg r j x
  have haj (j : I) : r.μ.avg (a j) ≤ α / τ :=
    (hprob j).trans (div_le_div_of_nonneg_right (hm j) ht0.le)
  have hat : (∑ j, r.μ.avg (a j)) ≤ M / τ := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hM ht0.le)
    rw [div_eq_mul_inv,sum_mul]
    exact sum_le_sum fun j _ => by simpa only [div_eq_mul_inv] using hprob j
  obtain ⟨give,hg⟩ := allocation r.ν r.D k hk'
  let w := fun i j x => give j (r.rare δ i x)
  have hw (i j : I) (x : J → A) : 0 ≤ w i j x ∧ w i j x ≤ δ := by
    obtain ⟨h,h'⟩ := (hg (r.rare δ i x)).1 j
    exact ⟨h,h'.trans (rare_bound r δ hd i x).2.2⟩
  have hl (i j : I) : Local (r.B i) (w i j) := by
    intro x x' he
    have hf : r.f i x = r.f i x' := funext fun y => r.hx i y x x' he
    have hh : r.rare δ i x = r.rare δ i x' := by
      funext y
      have hq : r.q i x = r.q i x' := congrArg r.ν.avg hf
      unfold Block.rare
      rw [hq,hf]
    exact congrArg (give j) hh
  have hs : (∑ j, ∑ i, r.μ.avg (w i j)) ≤ k * M := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hk0)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← avg_labels r.μ (w i),← avg_scale]
    exact avg_order r.μ fun x => (hg (r.rare δ i x)).2.1.trans
      (mul_le_mul_of_nonneg_left (rare_bound r δ hd i x).2.1 hk0)
  have hsel := selection r.μ r.B k hk α δ τ M ha hd ht0 hM0 a w hai haj hat hw hl hs
  have point (x : J → A) :
      (∑ i, r.ν.energy (r.ν.proj (r.used τ x) (r.rare δ i x))) ≤
      δ * (∑ i, r.q i x) + ∑ j, a j x * ∑ i, w i j x := by
    have hsx : (∑ j, a j x * ∑ i, w i j x) =
        ∑ i, ∑ j ∈ r.chosen τ x, w i j x := by
      rw [sum_comm (s := (univ : Finset I)) (t := r.chosen τ x)]
      simp only [Block.chosen,sum_filter,a,ite_mul,one_mul,zero_mul]
    rw [hsx,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hvar := (hg (r.rare δ i x)).2.2 (r.chosen τ x)
    rw [Law.var,Steps.mean_proj] at hvar
    have hsq : (r.ν.avg (r.rare δ i x))^2 ≤ δ * r.q i x := by
      obtain ⟨he,hq,hδ⟩ := rare_bound r δ hd i x
      rw [← he,sq]
      exact mul_le_mul hδ hq (ChargeAux.energy_nn r.ν _) hd
    exact (sub_le_iff_le_add'.mp hvar).trans (add_le_add hsq le_rfl)
  refine (avg_order r.μ point).trans ?_
  rw [avg_plus,avg_scale,avg_labels r.μ r.q]
  refine (add_le_add (mul_le_mul_of_nonneg_left hM hd) hsel).trans_eq ?_
  ring

end ReadK
