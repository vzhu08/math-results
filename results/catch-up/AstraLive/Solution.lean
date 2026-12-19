import AstraLive.Defs

namespace CatchUpStep

theorem advance {L W : Sign} (rules : Rules L W)
    (d : ℕ) (P : Sign)
    (closed : ∀ T g, P T g → ∀ x ∈ T, x < g → P (T.erase x) (g - x))
    (pairs : ∀ T g, P T g → 0 < g → ∃ p ∈ T, ∃ q ∈ T,
      p ≠ q ∧ p + q = d ∧ p + g < d)
    (R : Finset ℕ) (c : ℕ)
    (hr : d ∉ R) (hc : 0 < c) (hcd : c < d) (hp : P R c)
    (hl : L R (d + c)) (hw : W (insert d R) c) :
    ∃ T g, P T g ∧ 0 < g ∧ d + g ∈ T ∧ L T (d + g) := by
  obtain ⟨x, hx, hxw⟩ := rules.winning _ _ hw
  by_cases hxd : x = d
  · subst x
    rw [if_neg (show ¬ d < c by omega), Finset.erase_insert hr] at hxw
    obtain ⟨p, hpR, q, hqR, hpq, hsum, hpc⟩ := pairs R c hp hc
    have hlow := rules.losing _ _ hxw p hpR
    have hhigh := rules.losing _ _ hl p hpR
    rw [if_pos (show p < d - c by omega)] at hlow
    rw [if_pos (show p < d + c by omega)] at hhigh
    have hq : q ∈ R.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hqR⟩
    have hlow' := rules.losing _ _ hlow q hq
    have hhigh' := rules.losing _ _ hhigh q hq
    rw [if_neg (show ¬ q < d - c - p by omega),
      show q - (d - c - p) = c by omega] at hlow'
    rw [if_pos (show q < d + c - p by omega),
      show d + c - p - q = c by omega] at hhigh'
    exact (rules.exclusive _ _ hhigh' hlow').elim
  have hxR : x ∈ R := (Finset.mem_insert.mp hx).resolve_left hxd
  have hdR : d ∉ R.erase x := fun h => hr (Finset.mem_erase.mp h).2
  have herase : (insert d R).erase x = insert d (R.erase x) := by
    apply Finset.erase_insert_of_ne
    omega
  rw [herase] at hxw
  have hxl := rules.losing _ _ hl x hxR
  by_cases hxc : x < c
  · rw [if_pos hxc] at hxw
    rw [if_pos (show x < d + c by omega),
      show d + c - x = d + (c - x) by omega] at hxl
    exact advance rules d P closed pairs (R.erase x) (c - x)
      hdR (by omega) (by omega) (closed R c hp x hxR hxc) hxl hxw
  rw [if_neg hxc] at hxw
  by_cases heq : x = d + c
  · exact ⟨R, c, hp, hc, heq ▸ hxR, hl⟩
  have hdl := rules.losing _ _ hxw d (Finset.mem_insert_self _ _)
  rw [Finset.erase_insert hdR] at hdl
  by_cases hlt : x < d + c
  · rw [if_pos hlt] at hxl
    rw [if_neg (show ¬ d < x - c by omega),
      show d - (x - c) = d + c - x by omega] at hdl
    exact (rules.exclusive _ _ hxl hdl).elim
  rw [if_neg hlt] at hxl
  rw [if_pos (show d < x - c by omega),
    show x - c - d = x - (d + c) by omega] at hdl
  exact (rules.exclusive _ _ hdl hxl).elim
termination_by R.card
decreasing_by
  exact Finset.card_erase_lt_of_mem hxR

end CatchUpStep
