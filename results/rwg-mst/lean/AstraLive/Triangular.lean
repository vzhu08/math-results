import AstraLive.Components
import AstraLive.Counting

open Finset
open scoped Classical
noncomputable section
namespace RwgMst
variable {n K : ℕ}

def solve (n : ℕ) (u : ℕ → ℕ → ℝ) (r : ℕ → ℝ) :=
  (fun (v : ℕ → ℝ) (i : ℕ) => r i - ∑ j ∈ Ico 1 i, u i j * v j)^[n] (fun _ => 0)

/-- After n simultaneous substitutions the first n coordinates have settled. -/
theorem solve_eq (n : ℕ) (u : ℕ → ℕ → ℝ) (r x : ℕ → ℝ)
    (diag : ∀ i, u i i = 1)
    (eqn : ∀ i, 1 ≤ i → i ≤ n → (∑ j ∈ Icc 1 i, u i j * x j) = r i)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : solve n u r i = x i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have he := eqn i hi hin
    rw [Icc_eq_cons_Ico hi, sum_cons, diag, one_mul] at he
    unfold solve
    rw [Function.iterate_succ_apply']
    change r i - (∑ j ∈ Ico 1 i, u i j * solve n u r j) = x i
    rw [sub_eq_iff_eq_add, ← he]
    congr 1
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨hj1, hji⟩ := mem_Ico.mp hj
    rw [ih (fun k hk hkn => eqn k hk (Nat.le_succ_of_le hkn)) j hj1 (by omega)]

def prob (p : ℝ) (K t i : ℕ) :=
  ∑ w : Sample i K, if spans (seen w t) then mass p w else 0

def moment (p : ℝ) (K i : ℕ) :=
  ∑ w : Sample i K, if spans (seen w K) then mass p w * (treeCost w : ℝ) else 0

def coeff (p : ℝ) (K t i j : ℕ) :=
  (Nat.choose i j : ℝ) * tail p K t ^ (j * (i-j))

def rooted (p : ℝ) (K t i j : ℕ) :=
  (Nat.choose (i-1) (j-1) : ℝ) * tail p K t ^ (j * (i-j))

def conn (p : ℝ) (K n t : ℕ) := solve n (rooted p K t) (fun _ => 1)

def countMean (p : ℝ) (K n t i : ℕ) :=
  ∑ j ∈ Icc 1 i, coeff p K t i j * conn p K n t j

def firstMoment (p : ℝ) (K n : ℕ) :=
  solve n (coeff p K K) fun i => ∑ t ∈ range K, (countMean p K n t i - countMean p K n K i)

theorem conn_eq (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : conn p K n t i = prob p K t i := by
  apply solve_eq _ _ _ _ _ _ i hi hin
  · intro j
    simp [rooted]
  · exact fun j hj _ => root_sum p hK t ht j hj

theorem countMean_eq (p : ℝ) (hK : 0 < K) (t : ℕ) (ht : t ≤ K)
    (i : ℕ) (hin : i ≤ n) :
    countMean p K n t i =
      ∑ w : Sample i K, mass p w * ((blocks (seen w t)).card : ℝ) := by
  have he := block_sum p hK t ht (fun _ _ => 1) i
  simp only [sum_const, nsmul_eq_mul, mul_one] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
  rw [conn_eq p hK t ht j hj1 (hji.trans hin)]
  rfl

theorem firstMoment_eq (p : ℝ) (hK : 0 < K) (hn : 0 < n) :
    firstMoment p K n n = moment p K n := by
  apply solve_eq _ _ _ _ _ _ n hn le_rfl
  · intro i
    simp [coeff]
  intro i _ hin
  refine Eq.trans (block_sum p hK K le_rfl (fun _ w => (treeCost w : ℝ)) i).symm ?_
  simp only [cost_blocks, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  rw [countMean_eq p hK t (le_of_lt (mem_range.mp ht)) i hin,
    countMean_eq p hK K le_rfl i hin, ← sum_sub_distrib]
  exact sum_congr rfl fun w _ => mul_sub _ _ _

end RwgMst
