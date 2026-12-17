import AstraLive.Gap
import AstraLive.Limit

namespace FibSums.Gap

open Finset Filter Topology
open scoped Classical
noncomputable section

def liftSet (A : Finset ℤ) := A.image ((↑) : ℤ → ℝ)

theorem card_lift (A : Finset ℤ) : (liftSet A).card = A.card :=
  card_image_of_injective _ Int.cast_injective

theorem lifted (A : Finset ℤ) :
    (Charge.plus (liftSet A) (liftSet A)).card = (sums A).card ∧
    (Charge.diff (liftSet A) (liftSet A)).card = (diffs A).card := by
  have add : Charge.plus (liftSet A) (liftSet A) = liftSet (sums A) := by
    ext x
    simp only [Charge.plus,liftSet,mem_image,mem_product,sums]
    constructor
    · rintro ⟨⟨a,b⟩,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,rfl⟩
      exact ⟨i+j,⟨(i,j),⟨hi,hj⟩,rfl⟩,Int.cast_add _ _⟩
    · rintro ⟨_,⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩,rfl⟩
      exact ⟨(i,j),⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,(Int.cast_add _ _).symm⟩
  have sub : Charge.diff (liftSet A) (liftSet A) = liftSet (diffs A) := by
    ext x
    simp only [Charge.diff,liftSet,mem_image,mem_product,diffs]
    constructor
    · rintro ⟨⟨a,b⟩,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,rfl⟩
      exact ⟨i-j,⟨(i,j),⟨hi,hj⟩,rfl⟩,Int.cast_sub _ _⟩
    · rintro ⟨_,⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩,rfl⟩
      exact ⟨(i,j),⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,(Int.cast_sub _ _).symm⟩
  rw [add,sub,card_lift,card_lift]
  exact ⟨rfl,rfl⟩

theorem separate_set (A S : Finset ℤ) (hs : S ⊆ A) (u : ℕ → ℝ)
    (he : ∀ x ∈ S, ∃ i, u i = x) :
    ∃ (I : Finset ℕ) (B : Charge.Values), I.image u = liftSet S ∧
      Disjoint (I.image u) B ∧ I.image u ∪ B = liftSet A ∧ B.card = A.card-S.card := by
  choose! idx hidx using he
  let B := liftSet A \ liftSet S
  have hin : liftSet S ⊆ liftSet A := image_mono _ hs
  have eq : (S.image idx).image u = liftSet S := by
    rw [image_image]
    exact image_congr (fun x hx => hidx x hx)
  refine ⟨S.image idx,B,eq,?_⟩
  rw [eq]
  exact ⟨disjoint_sdiff_self_right,union_sdiff_of_subset hin,
    by rw [show B.card = _ from card_sdiff_of_subset hin,card_lift,card_lift]⟩

def seq (i : ℕ) : ℝ := Nat.fib (i+2)

theorem fib_growth : Lacunary.Growth seq (3/2) := by
  intro i
  constructor
  · unfold seq
    exact_mod_cast Nat.fib_pos.mpr (show 0 < i+2 by omega)
  unfold seq
  have h : 3*Nat.fib (i+2) ≤ 2*Nat.fib (i+1+2) := by
    rw [Nat.fib_add_two (n := i+1),show i+1+1=i+2 by omega,Nat.fib_add_two (n := i)]
    have := Nat.fib_mono (show i ≤ i+1 by omega)
    omega
  have h' : (3:ℝ)*Nat.fib (i+2) ≤ 2*Nat.fib (i+1+2) := by exact_mod_cast h
  linarith

private theorem term {x : ℤ} (h : IsFib x) (hne : x ≠ 0) : ∃ i, seq i = x := by
  obtain ⟨i,rfl⟩ := h
  rcases i with _|_|i
  · simp at hne
  · exact ⟨0,by simp [seq]⟩
  exact ⟨i,by simp [seq]⟩

theorem finite_upper :
    ∃ C : ℕ, ∀ A : Finset ℤ, (diffs A).card < (sums A).card →
      (fibPart A).card ≤ nonFib A + C*((nonFib A).sqrt+1) := by
  obtain ⟨C,hC⟩ := mstd (q := 3/2) (by norm_num)
  obtain ⟨p⟩ := Lacunary.choose_scale (q := 3/2) (by norm_num)
  refine ⟨2*C+2,fun A hA => ?_⟩
  let S := (fibPart A).erase 0
  have sub : S ⊆ A := (erase_subset _ _).trans (filter_subset _ _)
  have he (x) (hx : x ∈ S) := term (mem_filter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1
  obtain ⟨I,B,hS,hd,ha,hb⟩ := separate_set A S sub seq he
  have hi : I.card = S.card := by
    rw [← card_image_of_injective I (Lacunary.monotone p fib_growth).injective,hS,card_lift]
  have low : (fibPart A).card ≤ S.card+1 := by
    unfold S
    by_cases h : 0 ∈ fibPart A
    · exact (card_erase_add_one h).symm.le
    rw [erase_eq_of_notMem h]
    omega
  have out : B.card ≤ nonFib A + 1 := by unfold nonFib; omega
  have sq : B.card.sqrt ≤ (nonFib A).sqrt+1 := by
    have h' := Nat.sqrt_le_sqrt (out.trans (Nat.lt_succ_sqrt' (nonFib A)))
    rwa [Nat.sqrt_eq'] at h'
  have hm := hC seq fib_growth I B hd
  dsimp only at hm
  rw [ha,(lifted A).1,(lifted A).2,hi] at hm
  have h := hm hA
  nlinarith [Nat.mul_le_mul_left C sq]

theorem maximum_count :
    ∃ C : ℕ, ∀ r : ℕ, 25 ≤ r → ∃ M : ℕ,
      IsGreatest {m : ℕ | ∃ A : Finset ℤ, nonFib A = r ∧ (fibPart A).card = m ∧
        (diffs A).card < (sums A).card} M ∧ r-18 ≤ M ∧ M ≤ r + C*(r.sqrt+1) := by
  obtain ⟨C,hC⟩ := finite_upper
  refine ⟨C,fun r hr => ?_⟩
  let D := {m : ℕ | ∃ A : Finset ℤ, nonFib A = r ∧ (fibPart A).card = m ∧
    (diffs A).card < (sums A).card}
  obtain ⟨A,ha,hb,he⟩ := all_r r hr
  have low : r-18 ∈ D := ⟨A,ha,hb,by omega⟩
  have up : ∀ m ∈ D, m ≤ r + C*(r.sqrt+1) := by
    rintro m ⟨B,hr',hm,h⟩
    simpa only [hr',hm] using hC B h
  have bd : BddAbove D := ⟨_,fun m hm => up m hm⟩
  have mem := Nat.sSup_mem (s := D) ⟨_,low⟩ bd
  exact ⟨sSup D,⟨mem,fun _ h => le_csSup bd h⟩,le_csSup bd low,up _ mem⟩

end
end FibSums.Gap
