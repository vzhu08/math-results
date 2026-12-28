import AstraLive.Common
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier

theorem packed (F : Set ℝ) {R w : ℝ} (hR : 0 ≤ R) (hw : 0 < w)
    (hp : ∀ x ∈ F, |x| ≤ R)
    (hh : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → w ≤ |x - y|) :
    ∃ E : Finset ℝ, (∀ x, x ∈ E ↔ x ∈ F) ∧ (E.card : ℝ) ≤ 2 * R * w⁻¹ + 1 := by
  classical
  let b := (2 * R) / w
  let j (x : ℝ) := ⌊(x+R)/w⌋₊
  have hmono (x : ℝ) (hx : x ∈ F) (y : ℝ) (hy : y ∈ F) (hlt : x < y) : j x < j y := by
    have h := hh x hx y hy hlt.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at h
    have hn : 0 ≤ x + R := by linarith [(abs_le.mp (hp x hx)).1]
    apply Nat.le_floor
    rw [Nat.cast_succ, le_div_iff₀ hw, add_mul, one_mul]
    linarith [(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hn hw.le))]
  have hi : F.InjOn j := by
    intro x hx y hy he
    rcases lt_trichotomy x y with lt|eq|gt
    · exact ((hmono _ hx _ hy lt).ne he).elim
    · exact eq
    exact ((hmono _ hy _ hx gt).ne he.symm).elim
  let G := Finset.range (⌊b⌋₊+1)
  have sub : j '' F ⊆ (G : Set ℕ) := by
    rintro _ ⟨x,hx,rfl⟩
    have h := (abs_le.mp (hp _ hx)).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith : x+R ≤ 2*R) hw.le)))
  have hf := Set.Finite.of_finite_image (G.finite_toSet.subset sub) hi
  refine ⟨hf.toFinset, fun _ => hf.mem_toFinset, ?_⟩
  have hcard : (hf.toFinset.image j).card = hf.toFinset.card :=
    Finset.card_image_of_injOn (by simpa using hi)
  have hin : hf.toFinset.image j ⊆ G := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact sub ⟨_,hf.mem_toFinset.mp hx,rfl⟩
  have hb := Finset.card_le_card hin
  rw [hcard, Finset.card_range] at hb
  have he : (hf.toFinset.card : ℝ) ≤ ⌊b⌋₊ + (1 : ℝ) := by exact_mod_cast hb
  rw [← div_eq_mul_inv]
  exact he.trans (add_le_add_left (Nat.floor_le (by unfold b; positivity)) _)

end AsymmetricFourier
