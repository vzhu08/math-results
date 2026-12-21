import AstraLive.Outer
import AstraLive.Adaptive
import AstraLive.Covariance
import AstraLive.Drop

open Finset
namespace ReadK
variable {J K A I : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype A] [Fintype I]


namespace SplitAux

variable (r : Block J K A I)

theorem rare_x (δ : ℝ) (i : I) (y : K → A) :
    Local (r.B i) (fun x => r.rare δ i x y) := by
  intro x x' he
  have hf : r.f i x = r.f i x' := funext (fun t => r.hx i t x x' he)
  have hq : r.q i x = r.q i x' := congrArg r.ν.avg hf
  dsimp only [Block.rare]
  rw [hq, hf]

theorem rare_y (δ : ℝ) (i : I) (x : J → A) :
    Local (r.D i) (r.rare δ i x) := by
  intro y y' he
  simp only [Block.rare, r.hy i x y y' he]

theorem frequent_local (τ z : ℝ) (x : J → A) :
    Local (r.used τ x) (pgf (fun i => r.frequent τ i x) z) := by
  intro y y' he
  refine prod_congr rfl fun i _ => ?_
  by_cases h : τ ≤ r.q i x
  · have hi : i ∈ r.chosen τ x := mem_filter.mpr ⟨mem_univ _, h⟩
    have hf := r.hy i x y y' (fun j hj => he j (mem_biUnion.mpr ⟨i, hi, hj⟩))
    simp only [Block.frequent, hf]
  · simp only [Block.frequent, ite_eq_right h]

theorem rare_energy (δ : ℝ) (hd : 0 ≤ δ) (i : I) :
    r.μ.energy (fun x => r.ν.avg (r.rare δ i x)) ≤ δ * r.μ.avg (r.q i) := by
  rw [← CovAux.scale]
  apply CovAux.mono
  intro x
  dsimp only
  have hq : 0 ≤ r.q i x := (CovAux.bounds r.ν (f := r.f i x) (fun y => by
    rcases r.hi i x y with h | h <;> simp [h])).1
  by_cases h : r.q i x ≤ δ
  · have he : r.rare δ i x = r.f i x := by funext y; simp [Block.rare, h]
    rw [he, sq]
    exact mul_le_mul_of_nonneg_right h hq
  · have he : r.rare δ i x = fun _ => 0 := by funext y; simp [Block.rare, h]
    rw [he, ProductAux.const, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hd hq

theorem rare_variance (k : ℕ) (hk : ∀ j, (users r.B j).card ≤ k)
    (hk' : ∀ j, (users r.D j).card ≤ k) (δ M : ℝ) (hd : 0 ≤ δ)
    (hM : (∑ i, r.μ.avg (r.q i)) ≤ M) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    r.μ.var (fun x => r.ν.avg (pgf (fun i => r.rare δ i x) z)) ≤ (2:ℝ)^k * δ * M := by
  refine (outer r.μ r.ν r.B r.D k hk hk' (r.rare δ) (rare_x r δ) (rare_y r δ)
    (rare_hit r δ) z hz hz').trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) k)
  refine (sum_le_sum (fun i _ => rare_energy r δ hd i)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hM hd

theorem projected_variance (k : ℕ) (hk' : ∀ j, (users r.D j).card ≤ k)
    (δ τ : ℝ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    r.μ.avg (fun x =>
      r.ν.var (r.ν.proj (r.used τ x) (pgf (fun i => r.rare δ i x) z))) ≤
      (2:ℝ)^k * r.μ.avg (fun x =>
        ∑ i, r.ν.energy (r.ν.proj (r.used τ x) (r.rare δ i x))) := by
  rw [← CovAux.scale]
  exact CovAux.mono _ fun x =>
    projected_pgf r.ν r.D k hk' (fun i => r.rare δ i x) (fun i => rare_y r δ i x)
      (fun i y => rare_hit r δ i x y) z hz hz' (r.used τ x)

end SplitAux


open SplitAux

theorem split (r : Block J K A I) (k : ℕ)
    (hk : ∀ j, (users r.B j).card ≤ k) (hk' : ∀ j, (users r.D j).card ≤ k)
    (α δ τ M : ℝ) (ha : 0 ≤ α) (had : α < δ) (hdt : δ < τ) (ht : τ < 1)
    (hm : ∀ i, r.μ.avg (r.q i) ≤ α) (hM : (∑ i, r.μ.avg (r.q i)) ≤ M)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |r.gen r.f z - r.gen (r.frequent τ) z * r.gen (r.rare δ) z| ≤
      r.middle δ τ + Real.sqrt ((2:ℝ)^k * δ * M) +
        Real.sqrt ((2:ℝ)^k * M * (δ + k*α/τ + k*Real.sqrt (δ/τ))) := by
  let G := fun x => pgf (fun i => r.frequent τ i x) z
  let H := fun x => pgf (fun i => r.rare δ i x) z
  have hg (x : J → A) (y : K → A) : 0 ≤ G x y ∧ G x y ≤ 1 :=
    pgf_bounds (fun i => r.frequent τ i x) z hz hz' y (fun i => frequent_hit r τ i x y)
  have hc := covariance r.μ r.ν (r.used τ) G H hg (frequent_local r τ z)
  have houter := rare_variance r k hk hk' δ M (ha.trans had.le) hM z hz hz'
  have hin : r.μ.avg (fun x => r.ν.var (r.ν.proj (r.used τ x) (H x))) ≤
      (2:ℝ)^k * M * (δ + k*α/τ + k*Real.sqrt (δ/τ)) := by
    refine (projected_variance r k hk' δ τ z hz hz').trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (adaptive r k hk hk' α δ τ M ha had hdt ht hm hM)
      (pow_nonneg (by norm_num) _)
  rw [add_assoc]
  exact (abs_sub_le (r.gen r.f z) (r.μ.avg (fun x => r.ν.avg (fun y => G x y * H x y)))
    (r.gen (r.frequent τ) z * r.gen (r.rare δ) z)).trans
    (add_le_add (omission r δ τ hdt z hz hz') (hc.trans
      (add_le_add (Real.sqrt_le_sqrt houter) (Real.sqrt_le_sqrt hin))))

end ReadK
