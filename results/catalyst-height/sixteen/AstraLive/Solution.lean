import AstraLive.Lower

theorem CatalystHeight.minimum_sixteen :
    IsLeast {H : ℤ | ∃ (e : ℤ) (u v : Fin 3 → Fin 2 → ℤ), 0 < e ∧
      (∀ i, |u i 0 * v i 1 - u i 1 * v i 0| = 1) ∧
      ∀ a b c, |e * (27 * u 0 a * u 1 b * u 2 c - 8 * v 0 a * v 1 b * v 2 c)| ≤ H} 16 := by
  refine ⟨CatalystHeight.witness, ?_⟩
  rintro H ⟨e,u,v,he,hd,h⟩
  by_contra! hl
  have hle : H ≤ 15 := by omega
  exact CatalystHeight.lower e u v he hd fun a b c => (h a b c).trans hle
