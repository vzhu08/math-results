import AstraLive.Defs

namespace StrictMPF

private def Small (a b : ℕ) : Prop :=
  (a = 1 ∧ 12 < b ∧ b % 2 = 0) ∨ (a = 2 ∧ 12 < b ∧ b % 2 = 1)

private theorem other_small {a b p : ℕ} (hp : p.Prime) (big : 12 < p)
    (mul : a * b = 2 * p) (dvd : p ∣ a) : Small b a := by
  obtain ⟨t, rfl⟩ := dvd
  rw [Nat.mul_assoc, Nat.mul_comm 2] at mul
  have tb := Nat.eq_of_mul_eq_mul_left hp.pos mul
  have hb : b ∣ 2 := ⟨t, by rw [Nat.mul_comm b, tb]⟩
  have odd := hp.eq_two_or_odd
  rcases (Nat.dvd_prime Nat.prime_two).mp hb with rfl | rfl
  · rw [Nat.mul_one] at tb
    subst t
    unfold Small
    omega
  · have ht : t = 1 := by omega
    subst t
    rw [Nat.mul_one]
    unfold Small
    omega

private theorem propagate {V : Type} (h k : V → ℕ)
    (localShape : ∀ x, Small (h x) (k x) ∨ Small (k x) (h x))
    (connected : ∀ x y, Relation.ReflTransGen (fun u v => h u = h v ∨ k u = k v) x y)
    (x : V) (start : Small (h x) (k x)) :
    ∀ y, h y = h x ∧ 12 < k y := by
  intro y
  suffices h y = h x ∧ Small (h y) (k y) by
    unfold Small at *
    omega
  induction connected x y with
  | refl => exact ⟨rfl, start⟩
  | @tail y z _ step ih =>
    have lz := localShape z
    change h y = h z ∨ k y = k z at step
    unfold Small at lz ih ⊢
    omega

theorem degree_rigidity {V : Type} [Nonempty V] (h k : V → ℕ)
    (degrees : ∀ x, ∃ p : ℕ, p.Prime ∧ 12 < p ∧ h x * k x = 2 * p)
    (connected : ∀ x y, Relation.ReflTransGen (fun u v => h u = h v ∨ k u = k v) x y) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧
      ((∀ x, h x = d ∧ 12 < k x) ∨ (∀ x, k x = d ∧ 12 < h x)) := by
  have shape : ∀ x, Small (h x) (k x) ∨ Small (k x) (h x) := by
    intro x
    obtain ⟨p, hp, big, eq⟩ := degrees x
    have dvd : p ∣ h x * k x := by rw [eq]; exact Nat.dvd_mul_left p 2
    rcases hp.dvd_mul.mp dvd with a | b
    · exact Or.inr (other_small hp big eq a)
    · exact Or.inl (other_small hp big ((Nat.mul_comm _ _).trans eq) b)
  obtain ⟨x⟩ := ‹Nonempty V›
  rcases shape x with left | right
  · exact ⟨h x, by unfold Small at left; omega, Or.inl (propagate h k shape connected x left)⟩
  · have rev : ∀ u v, Relation.ReflTransGen (fun a b => k a = k b ∨ h a = h b) u v := by
      intro u v
      induction connected u v with
      | refl => exact .refl
      | tail _ step ih => exact .tail ih (Or.symm step)
    exact ⟨k x, by unfold Small at right; omega,
      Or.inr (propagate k h (fun y => (shape y).symm) rev x right)⟩

end StrictMPF
