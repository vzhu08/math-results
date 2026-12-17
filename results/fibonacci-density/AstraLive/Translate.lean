import AstraLive.Codegrees
import AstraLive.Uniform

namespace FibSums.Lacunary

open Finset
noncomputable section
open scoped Classical

private theorem common {q : ℝ} {u : ℕ → ℝ} (p : Scale q) (hu : Growth u q)
    (B : Finset ℝ) (f : ℝ → ℝ) (hf : Function.Injective f) (z x y : ℝ) (hxy : x < y) :
    (B.filter (fun b => x + f b ∈ Set.range (fun i => z + u i) ∧
      y + f b ∈ Set.range (fun i => z + u i))).card ≤ p.L := by
  let D := Set.range (fun i => z + u i)
  let S := B.filter (fun b => x + f b ∈ D ∧ y + f b ∈ D)
  have pt (b) (hb : b ∈ S) : ∃ r : ℕ × ℕ, z + u r.1 = x + f b ∧ z + u r.2 = y + f b := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (mem_filter.mp hb).2
    exact ⟨(i,j),hi,hj⟩
  choose! r hr using pt
  have inj : Set.InjOn r ↑S := by
    intro a ha b hb e
    have h := (hr a ha).1
    rw [e] at h
    exact hf (by linarith [(hr b hb).1])
  change S.card ≤ _
  rw [← card_image_iff.mpr inj]
  apply differences p hu (y-x)
  intro w hw
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  obtain ⟨ha,hb'⟩ := hr b hb
  exact ⟨(monotone p hu).lt_iff_lt.mp (by linarith),by linarith⟩

theorem translates {q : ℝ} (hq : 1 < q) :
    ∃ C : ℕ, ∀ u : ℕ → ℝ, Growth u q → ∀ (B : Finset ℝ) (f : ℝ → ℝ),
      Function.Injective f → ∀ z : ℝ,
      (hits B f (Set.range fun i => z + u i)).card^2 ≤ C*B.card^3 := by
  obtain ⟨p⟩ := choose_scale hq
  refine ⟨p.L+1,fun u hu B f hf z => codegrees _ _ _ _ ?_⟩
  intro x _ y _ h
  rcases lt_or_gt_of_ne h with hl|hl
  · exact common p hu B f hf z x y hl
  simpa only [and_comm] using common p hu B f hf z y x hl

end
end FibSums.Lacunary
