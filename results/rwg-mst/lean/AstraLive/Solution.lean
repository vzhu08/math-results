import AstraLive.Triangular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

theorem RwgMst.conditional_mean (n K : ℕ) (p : ℝ)
    (hn : 0 < n) (hK : 0 < K) (hp : 0 ≤ p) (hp' : p ≤ 1) (h : n = 1 ∨ 0 < p) :
    let E := {e : Fin n × Fin n // e.1 < e.2}
    let Ω := E → Fin (K + 1)
    let mass := fun w : Ω => ∏ e, if (w e).val = 0 then 1 - p else p / (K : ℝ)
    let spans := fun S : Finset E => ∀ D : Finset (Fin n), D.Nonempty → D ≠ Finset.univ →
      ∃ e ∈ S, (e.val.1 ∈ D ∧ e.val.2 ∉ D) ∨ (e.val.2 ∈ D ∧ e.val.1 ∉ D)
    let present := fun w : Ω => Finset.univ.filter (fun e => (w e).val ≠ 0)
    let cost := fun w : Ω => sInf {r : ℕ | ∃ S : Finset E, S ⊆ present w ∧
      S.card = n - 1 ∧ spans S ∧ r = ∑ e ∈ S, (w e).val}
    let ok := Finset.univ.filter (fun w : Ω => spans (present w))
    let q := fun t : ℕ => 1 - p * t / K
    let a := fun t i j : ℕ => (Nat.choose i j : ℝ) * q t ^ (j * (i - j))
    let b := fun t i j : ℕ => (Nat.choose (i - 1) (j - 1) : ℝ) * q t ^ (j * (i - j))
    let solve := fun (u : ℕ → ℕ → ℝ) (r : ℕ → ℝ) =>
      (fun (v : ℕ → ℝ) (i : ℕ) => r i - ∑ j ∈ Finset.Ico 1 i, u i j * v j)^[n] (fun _ => 0)
    let c := fun t => solve (b t) (fun _ => 1)
    let d := fun t (i : ℕ) => ∑ j ∈ Finset.Icc 1 i, a t i j * c t j
    let m := solve (a K) (fun i => ∑ t ∈ Finset.range K, (d t i - d K i))
    0 < c K n ∧ (∑ w ∈ ok, mass w) = c K n ∧
      (∑ w ∈ ok, mass w * (cost w : ℝ)) / (∑ w ∈ ok, mass w) = m n / c K n := by
  intro E Ω mass spans present cost ok q a b solve c d m
  have prob_eq : (∑ w ∈ ok, mass w) = RwgMst.prob p K K n := by
    unfold ok RwgMst.prob
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [RwgMst.seen_final (show RwgMst.Sample n K from w)]
    by_cases hw : spans (present w)
    · exact (ite_eq_left hw).trans (ite_eq_left (show RwgMst.spans (RwgMst.present w) from hw)).symm
    · exact (ite_eq_right hw).trans (ite_eq_right (show ¬ RwgMst.spans (RwgMst.present w) from hw)).symm
  have moment_eq : (∑ w ∈ ok, mass w * (cost w : ℝ)) = RwgMst.moment p K n := by
    unfold ok RwgMst.moment
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    rw [RwgMst.seen_final (show RwgMst.Sample n K from w)]
    by_cases hw : spans (present w)
    · exact (ite_eq_left hw).trans (ite_eq_left (show RwgMst.spans (RwgMst.present w) from hw)).symm
    · exact (ite_eq_right hw).trans (ite_eq_right (show ¬ RwgMst.spans (RwgMst.present w) from hw)).symm
  have hc : c K n = RwgMst.prob p K K n := RwgMst.conn_eq p hK K le_rfl n hn le_rfl
  have hm : m n = RwgMst.moment p K n := RwgMst.firstMoment_eq p hK hn
  rw [hc, hm, prob_eq, moment_eq]
  exact ⟨RwgMst.connection_pos p hn hK hp hp' h, rfl, rfl⟩
