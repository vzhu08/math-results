import AstraLive.Action
import AstraLive.Mixing
import AstraLive.Bound

theorem SuzukiTransversal.three_ut (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (hm : 0 < m) (hq : Fintype.card F = 2 ^ (2*m + 1)) :
    let θ := 2 ^ (m+1)
    let Ω := Option (F × F)
    let L := fun a b : F => Option.map (fun p : F × F =>
      (a + p.1, b + p.2 + a ^ θ * p.1))
    let D := fun h : F => Option.map (fun p : F × F =>
      (h * p.1, h ^ (θ+1) * p.2))
    let J : Ω → Ω := fun x => match x with
      | none => some (0, 0)
      | some (a, b) =>
        if a = 0 ∧ b = 0 then none else
          let N := a ^ (θ+2) + a*b + b ^ θ
          some (b / N, a / N)
    ∀ G : (Ω → Ω) → Prop,
      G id → (∀ f g, G f → G g → G (f ∘ g)) →
      (∀ a b, G (L a b)) → (∀ h, h ≠ 0 → G (D h)) → G J →
      ∀ x y z : Ω, x ≠ y → x ≠ z → y ≠ z →
      ∀ color : Ω → Fin 3, Function.Surjective color →
      ∃ g, G g ∧ color (g x) ≠ color (g y) ∧ color (g x) ≠ color (g z) ∧
        color (g y) ≠ color (g z) := by
  have hc : 8 ≤ Fintype.card F := by
    rw [hq]
    change 2 ^ 3 ≤ 2 ^ (2*m+1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact SuzukiTransversal.of_cross F m hm hq
    (SuzukiTransversal.mixing _ hc (SuzukiTransversal.graph_bound m hq hc))
