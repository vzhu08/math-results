import AstraLive.Counts

noncomputable section
open Finset Filter Topology
namespace FibSums

theorem exact_counts (n : ℕ) (hn : 4 ≤ n) :
    (exampleSet n).card = 2 * n + 24 ∧ (fibPart (exampleSet n)).card = n + 3 ∧
    nonFib (exampleSet n) = n + 21 ∧
    (sums (exampleSet n)).card = (diffs (exampleSet n)).card + 1 := by
  have h := total_count hn
  have h' := fib_count hn
  exact ⟨h, h', by unfold nonFib; omega, excess_one n hn⟩

theorem all_r (r : ℕ) (hr : 25 ≤ r) :
    ∃ A : Finset ℤ, nonFib A = r ∧ (fibPart A).card = r - 18 ∧
      (sums A).card = (diffs A).card + 1 := by
  have ⟨_, hf, hn, he⟩ := exact_counts (r - 21) (by omega)
  exact ⟨exampleSet (r - 21), by omega, by omega, he⟩

theorem half_limit :
    ∃ A : ℕ → Finset ℤ, (∀ n, (sums (A n)).card > (diffs (A n)).card) ∧
      Tendsto (fun n => (A n).card) atTop atTop ∧
      Tendsto (fun n => ratio (A n)) atTop (𝓝 (1 / 2)) := by
  let A (n : ℕ) := exampleSet (n + 4)
  have hc (n : ℕ) : (A n).card = 2 * n + 32 := by
    unfold A
    rw [(exact_counts (n + 4) (by omega)).1]
    omega
  have ht : Tendsto (fun n => (A n).card) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro n
    rw [hc]
    change n ≤ _
    omega
  refine ⟨A, fun n => ?_, ht, ?_⟩
  · unfold A
    rw [(exact_counts (n + 4) (by omega)).2.2.2]
    omega
  have hcast : Tendsto (fun n => ((A n).card : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hz : Tendsto (fun n => (9 : ℝ) / (A n).card) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcast
  have he (n : ℕ) : ratio (A n) = 1 / 2 + 9 / (A n).card := by
    have hn : nonFib (A n) = n + 25 := (exact_counts (n + 4) (by omega)).2.2.1
    rw [ratio, hc, hn]
    push_cast
    rw [← sub_eq_iff_eq_add, ← sub_div, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  simp_rw [he]
  simpa only [add_zero] using hz.const_add (1 / 2 : ℝ)

end FibSums
