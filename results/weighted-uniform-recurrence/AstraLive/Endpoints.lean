import AstraLive.Model

namespace URec.Elim

open Set Finset
open scoped Classical
noncomputable section

theorem endpoints {ι : Type} [Finite ι] (a b : ι → ℝ) :
    (∃ t : ℝ, ∀ i, a i * t + b i ≤ 0) ↔
    (∀ i, a i = 0 → b i ≤ 0) ∧
    (∀ i j, a i < 0 → 0 < a j → a j * b i ≤ a i * b j) := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨fun i hi => by simpa [hi] using ht i, ?_⟩
    intro i j hi hj
    have h₁ := mul_le_mul_of_nonneg_left (ht i) hj.le
    have h₂ := mul_le_mul_of_nonpos_left (ht j) hi.le
    linarith only [h₁,h₂]
  rintro ⟨hz,hpair⟩
  let _ := Fintype.ofFinite ι
  let r (i : ι) := -b i / a i
  let L := Finset.univ.filter (fun i => a i < 0)
  let U := Finset.univ.filter (fun i => 0 < a i)
  have hl (i) : i ∈ L ↔ a i < 0 := by simp [L]
  have hu (i) : i ∈ U ↔ 0 < a i := by simp [U]
  have ok (t : ℝ) (lo : ∀ i ∈ L, r i ≤ t) (up : ∀ i ∈ U, t ≤ r i) :
      ∀ i, a i*t+b i ≤ 0 := by
    intro i
    rcases lt_trichotomy (a i) 0 with h|h|h
    · have := (div_le_iff_of_neg h).mp (lo _ ((hl i).mpr h))
      linarith
    · simpa [h] using hz i h
    · have := (le_div_iff₀ h).mp (up _ ((hu i).mpr h))
      linarith
  by_cases hL : L.Nonempty
  · obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image L r hL
    refine ⟨r i,ok _ hmax ?_⟩
    intro j hj
    have h₁ := (hl i).mp hi
    have h₂ := (hu j).mp hj
    have he : a i * r i = -b i := mul_div_cancel₀ _ h₁.ne
    apply (le_div_iff₀ h₂).mpr
    apply le_of_mul_le_mul_left _ (neg_pos.mpr h₁)
    nlinarith only [hpair i j h₁ h₂,congrArg (fun z => z * a j) he]
  by_cases hU : U.Nonempty
  · obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image U r hU
    exact ⟨r i,ok _ (fun j hj => (hL ⟨j,hj⟩).elim) hmin⟩
  exact ⟨0,ok _ (fun j hj => (hL ⟨j,hj⟩).elim) (fun j hj => (hU ⟨j,hj⟩).elim)⟩

theorem Poly.zero : Poly (fun _ => 0) := by simpa using Poly.const 0
theorem Poly.one : Poly (fun _ => 1) := by simpa using Poly.const 1

theorem Signs.congr {p q : W → Prop} (h : Signs p) (e : ∀ w, p w ↔ q w) : Signs q :=
  (funext fun w => propext (e w) : p = q) ▸ h

theorem Signs.top : Signs (fun _ => True) := by
  simpa using Signs.le Poly.zero Poly.zero

theorem Signs.lt {f g} (hf : Poly f) (hg : Poly g) : Signs (fun w => f w < g w) :=
  (Signs.le hg hf).neg.congr (fun _ => not_le)

theorem Signs.each {ι : Type} [Finite ι] {p : ι → W → Prop}
    (hp : ∀ i, Signs (p i)) : Signs (fun w => ∀ i, p i w) := by
  classical
  let _ := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, Signs (fun w => ∀ i ∈ s, p i w) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Signs.top
  | @insert i s _ ih => simpa using (hp i).conj ih

end
end URec.Elim
