import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
theorem AstraLive.no_escape {ι : Type} (S : Finset ι) (v : ι → ℝ)
    (inside : ι → Prop) (a : ι) (ha : a ∈ S) (hp : 1 ≤ v a)
    (hb : ∀ i ∈ S, ¬ inside i → v i < 1)
    (step : ∀ i ∈ S, inside i → 0 < v i → ∃ j ∈ S, v i < v j) : False := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S v ⟨a, ha⟩
  have hone : 1 ≤ v i := le_trans hp (hmax a ha)
  have hin : inside i := by
    by_contra h
    exact (not_lt_of_ge hone) (hb i hi h)
  have hpos : 0 < v i := lt_of_lt_of_le zero_lt_one hone
  obtain ⟨j, hj, hij⟩ := step i hi hin hpos
  exact (not_lt_of_ge (hmax j hj)) hij
