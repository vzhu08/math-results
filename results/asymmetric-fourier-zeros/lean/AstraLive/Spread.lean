import AstraLive.Common
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier

/-- Uniform gap bounds with a single constant absorbing finitely many exceptions. -/
def Spread (s : ℝ → ℝ) (L : Set ℝ) (α C : ℝ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x < y → α ≤ max C (s |x|) * (y-x)

theorem spread_of_gap {s : ℝ → ℝ} {u : ℤ → ℝ} (hu : StrictMono u)
    {α : ℝ} {N : ℕ} (hg : ∀ j : ℤ, N ≤ j.natAbs →
      α ≤ s |u j| * (u (j+1) - u j)) :
    ∃ C : ℝ, 0 < C ∧ Spread s (range u) α C := by
  let bad := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let c (j : ℤ) := α / (u (j+1) - u j)
  obtain ⟨B,hB⟩ := (bad.finite_toSet.image c).bddAbove
  let C := max 1 B
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
  have hij' : i+1 ≤ j := by have := hu.lt_iff_lt.mp hij; omega
  have hi := sub_pos.mpr (hu (show i < i+1 by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub (hu.monotone hij') le_rfl)
    (hC.le.trans (le_max_left _ _)))
  rcases le_or_gt N i.natAbs with hn|hn
  · exact (hg i hn).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hi.le)
  have hm : i ∈ bad := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hci : c i ≤ B := hB ⟨i,hm,rfl⟩
  exact (div_le_iff₀ hi).mp (hci.trans ((le_max_right _ _).trans (le_max_left _ _)))

theorem Spread.bound {s : ℝ → ℝ} {L : Set ℝ} {α C : ℝ}
    (hs : Spread s L α C) (hm : MonotoneOn s (Ici 0))
    {R x y : ℝ} (hx : x ∈ L) (hy : y ∈ L) (hxR : |x| ≤ R) (hyR : |y| ≤ R)
    (hne : x ≠ y) : α ≤ max C (s R) * |x-y| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h)]
    exact (hs x hx y hy h).trans (mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (hm (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr ((abs_nonneg _).trans hxR)) hxR)) (sub_nonneg.mpr h.le))
  rw [abs_of_pos (sub_pos.mpr h)]
  exact (hs y hy x hx h).trans (mul_le_mul_of_nonneg_right
    (max_le_max le_rfl (hm (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr ((abs_nonneg _).trans hyR)) hyR)) (sub_nonneg.mpr h.le))

theorem Spread.extend {s : ℝ → ℝ} {u : ℤ → ℝ} {β C : ℝ}
    (hs : Spread s (range u) β C) (hC : 0 < C) (hm : MonotoneOn s (Ici 0))
    (hu : StrictMono u) (ht : Tendsto u atTop atTop) :
    ∃ z : ℕ → ℝ, Function.Injective z ∧ (∀ i, z i ∉ range u) ∧
      Spread s (range u ∪ range z) (β/2) C := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 0))
  let d (n : ℕ) := J + (n : ℤ)
  let z (n : ℕ) := (u (d n) + u (d n+1))/2
  have lo (i : ℕ) : u (d i) < z i := by
    unfold z
    linarith [hu (show d i < d i + 1 by omega)]
  have hi (i : ℕ) : z i < u (d i+1) := by
    unfold z
    linarith [hu (show d i < d i + 1 by omega)]
  have hz : StrictMono z := by
    intro i j hij
    exact (hi i).trans_le ((hu.monotone (show d i + 1 ≤ d j by unfold d; omega)).trans (lo j).le)
  have hole (i : ℕ) (j : ℤ) : j ≤ d i ∨ d i+1 ≤ j := by omega
  refine ⟨z,hz.injective,?_,?_⟩
  · rintro i ⟨j,h⟩
    rcases hole i j with h'|h'
    · exact (hu.monotone h').not_gt ((lo i).trans_eq h.symm)
    exact (lt_irrefl _ (((hi i).trans_le (hu.monotone h')).trans_eq h))
  have left (i : ℤ) (y : ℝ) (hy : (u i + u (i+1))/2 ≤ y) :
      β/2 ≤ max C (s |u i|) * (y-u i) := by
    have h := hs _ ⟨i,rfl⟩ _ ⟨i+1,rfl⟩ (hu (show i < i+1 by omega))
    nlinarith [mul_nonneg (hC.le.trans (le_max_left C (s |u i|))) (sub_nonneg.mpr hy)]
  have right (i : ℕ) (y : ℝ) (hy : u (d i+1) ≤ y) :
      β/2 ≤ max C (s |z i|) * (y-z i) := by
    have ha := hJ (d i) (by unfold d; omega)
    have habs : |u (d i)| ≤ |z i| := by
      rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans (lo i).le)]
      exact (lo i).le
    have hle : max C (s |u (d i)|) ≤ max C (s |z i|) :=
      max_le_max le_rfl (hm (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) habs)
    refine (left (d i) (z i) le_rfl).trans (mul_le_mul hle ?_
      (sub_nonneg.mpr (lo i).le) (hC.le.trans (le_max_left _ _)))
    unfold z
    linarith
  intro x hx y hy he
  rcases hx with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hy with ⟨j,rfl⟩|⟨j,rfl⟩
  · have hij := hu.lt_iff_lt.mp he
    exact left i _ (by linarith [hu.monotone (show i+1 ≤ j by omega)])
  · have hij := hu.lt_iff_lt.mp (he.trans (hi j))
    refine left i _ ?_
    rcases eq_or_lt_of_le (show i ≤ d j by omega) with hej|hej
    · subst i; exact le_rfl
    linarith [hu.monotone (show i+1 ≤ d j by omega),lo j]
  · have hij := hu.lt_iff_lt.mp ((lo i).trans he)
    exact right i _ (hu.monotone (by omega))
  · have hij := hz.lt_iff_lt.mp he
    exact right i _ ((hu.monotone (show d i + 1 ≤ d j by unfold d; omega)).trans (lo j).le)

end AsymmetricFourier
