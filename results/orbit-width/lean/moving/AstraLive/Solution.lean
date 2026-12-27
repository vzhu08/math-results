import AstraLive.MovingSlots

theorem OrbitWidth.moving
    (G X S T B : Type) [Group G] [Fintype G] [Fintype X]
    [Fintype S] [Fintype T] [Fintype B]
    [MulAction G X] [MulAction G S] [MulAction G T]
    (s : S) (t : T) (x : X) (J : Finset B)
    (trans : ∀ z : S, ∃ g : G, g • s = z)
    (freeS : ∀ (g : G) (y : X), g • s = s → g • y = y → g = 1)
    (freeT : ∀ g : G, g • t = t → g • x = x → g = 1)
    (card : J.card * Fintype.card S = Fintype.card G)
    (blocks : Fintype.card B = Fintype.card X) :
    (Function.Injective (fun g : G => (g • x, g • t))) ∧
    ∃ f : (↥J × X × S) ≃ (B × G),
      (∀ (a : ↥J) (y : X) (z : S),
        (f (a, y, z)).2 • s = z) ∧
      (∀ (g : G) (a : ↥J) (y : X) (z : S),
        f (a, g • y, g • z) = ((f (a, y, z)).1, g * (f (a, y, z)).2)) := by
  exact OrbitWidth.movingSlots G X S T B s t x J trans freeS freeT card blocks
