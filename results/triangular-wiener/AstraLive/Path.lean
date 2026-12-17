import AstraLive.Defs

/-! Linearization of the sum along a path and its diagonal quadratic bound. -/
noncomputable section
open Finset
namespace Wiener
variable {n : ℕ} {d : Vec n}

def lin (d v : Vec n) := ∑ i, neighbors d i * v i

lemma lin_edges (d v : Vec n) : lin d v =
    (∑ i : Fin n, d i.succ * v i.castSucc) + ∑ i : Fin n, d i.castSucc * v i.succ := by
  simp only [lin, neighbors, add_mul, sum_add_distrib]
  conv_lhs =>
    lhs
    rw [Fin.sum_univ_castSucc]
  conv_lhs =>
    rhs
    rw [Fin.sum_univ_succ]
  simp

lemma lin_self (d : Vec n) : lin d d = 2 * path d := by
  rw [lin_edges, two_mul]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma neighbors_bounds {M : ℝ} (hl : ∀ i, 0 ≤ d i) (hu : ∀ i, d i ≤ M)
    (i : V n) : 0 ≤ neighbors d i ∧ neighbors d i ≤ 2 * M := by
  have hm := (hl i).trans (hu i)
  have hr : ∀ j : V n, Fin.lastCases (motive := fun _ => ℝ) 0 (fun k => d k.succ) j ∈
      Set.Icc 0 M := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using (show (0 : ℝ) ∈ Set.Icc 0 M from ⟨le_rfl, hm⟩)
    | cast k => simpa using (show d k.succ ∈ Set.Icc 0 M from ⟨hl _, hu _⟩)
  have hs : ∀ j : V n, Fin.cases (motive := fun _ => ℝ) 0 (fun k => d k.castSucc) j ∈
      Set.Icc 0 M := by
    intro j
    induction j using Fin.cases with
    | zero => simpa using (show (0 : ℝ) ∈ Set.Icc 0 M from ⟨le_rfl, hm⟩)
    | succ k => simpa using (show d k.castSucc ∈ Set.Icc 0 M from ⟨hl _, hu _⟩)
  rw [two_mul]
  exact ⟨add_nonneg (hr i).1 (hs i).1, add_le_add (hr i).2 (hs i).2⟩

lemma neighbor_edge (hd : ∀ i, 0 ≤ d i) (k : Fin n) :
    d k.succ ≤ neighbors d k.castSucc ∧ d k.castSucc ≤ neighbors d k.succ := by
  simp only [neighbors, Fin.lastCases_castSucc, Fin.cases_succ, le_add_iff_nonneg_right,
    le_add_iff_nonneg_left]
  constructor
  · generalize k.castSucc = j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simpa using hd j.castSucc
  · generalize k.succ = j
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simpa using hd j.succ

def ratio (d : Vec n) (i : Fin n) : ℝ := d i.castSucc / d i.succ

lemma ratio_pos (hd : ∀ i, 0 < d i) (i : Fin n) : 0 < ratio d i :=
  div_pos (hd _) (hd _)

lemma ratio_mono (hd : ∀ i, 0 < d i) (hc : ∀ i, neighbors d i ≤ 2 * d i) :
    Monotone (ratio d) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have h := hc i.castSucc.succ
    unfold neighbors at h
    rw [Fin.succ_castSucc, Fin.lastCases_castSucc, ← Fin.succ_castSucc, Fin.cases_succ] at h
    unfold ratio
    rw [← Fin.succ_castSucc, div_le_div_iff₀ (hd _) (hd _)]
    nlinarith [sq_nonneg (d i.castSucc.castSucc - d i.succ.succ),
      mul_self_le_mul_self (add_nonneg (hd i.succ.succ).le (hd i.castSucc.castSucc).le) h]

lemma collect (hd : ∀ i, 0 < d i) (e : Vec n) :
    (∑ i : Fin n, e i.castSucc / ratio d i) + (∑ i : Fin n, ratio d i * e i.succ)
      = ∑ i, neighbors d i / d i * e i := by
  have h := lin_edges d (fun i => e i / d i)
  unfold lin at h
  calc
    _ = (∑ i : Fin n, d i.succ * (e i.castSucc / d i.castSucc)) +
        ∑ i : Fin n, d i.castSucc * (e i.succ / d i.succ) := by
      congr 1 <;> apply sum_congr rfl <;> intro i _ <;> unfold ratio <;>
        field_simp [(hd i.castSucc).ne', (hd i.succ).ne']
    _ = _ := by rw [← h]; apply sum_congr rfl; intros; ring

end Wiener
