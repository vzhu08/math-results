module

public import Crossings.Path
public import Crossings.Sum
public import Crossings.Cone
public import Mathlib.Algebra.Polynomial.RuleOfSigns

@[expose] public section
noncomputable section
namespace Crossings
open SimpleGraph
open scoped Polynomial

/-- The two graphs in a realization have the same order and size. -/
def Realizes (f : ℝ → ℝ) : Prop :=
  ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
    Fintype.card V = Fintype.card W ∧ Nat.card G.edgeSet = Nat.card H.edgeSet ∧
    ∀ x, C G x - C H x = f x

namespace Realizes
variable {f g : ℝ → ℝ}

theorem zero : Realizes (fun _ => 0) :=
  ⟨_, _, inferInstance, inferInstance, pathGraph 1, pathGraph 1, rfl, rfl, fun _ => sub_self _⟩

theorem add (a : Realizes f) (b : Realizes g) : Realizes (fun x => f x + g x) := by
  obtain ⟨V, W, i, j, G, H, hn, he, h⟩ := a
  obtain ⟨V', W', i', j', G', H', hn', he', h'⟩ := b
  refine ⟨_, _, inferInstance, inferInstance, G ⊕g G', H ⊕g H', ?_, ?_, fun x => ?_⟩
  · simp only [Fintype.card_sum, hn, hn']
  · rw [edges_sum, edges_sum, he, he']
  · dsimp only
    rw [C_sum, C_sum, ← h x, ← h' x]
    ring

theorem neg (a : Realizes f) : Realizes (fun x => -f x) := by
  obtain ⟨V, W, i, j, G, H, hn, he, h⟩ := a
  exact ⟨W, V, j, i, H, G, hn.symm, he.symm, fun x => by dsimp only; rw [← h x, neg_sub]⟩

theorem copies (a : Realizes f) (n : ℕ) : Realizes (fun x => (n : ℝ) * f x) := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    simpa only [Nat.cast_succ, add_mul, one_mul] using ih.add a

theorem scale (a : Realizes f) (z : ℤ) : Realizes (fun x => (z : ℝ) * f x) := by
  cases z with
  | ofNat n => simpa using a.copies n
  | negSucc n => simpa only [Int.cast_negSucc, Nat.cast_succ, neg_mul] using (a.copies (n + 1)).neg

/-- A second difference of paths, with the two sides balanced in vertices and edges. -/
theorem power (n : ℕ) : Realizes (fun x => x^(n+3)) := by
  refine ⟨_, _, inferInstance, inferInstance,
    pathGraph (n+3) ⊕g pathGraph (n+1), pathGraph (n+2) ⊕g pathGraph (n+2), ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · rw [edges_sum, edges_sum, path_edges (n+2), path_edges n, path_edges (n+1)]
    omega
  · intro x
    rw [C_sum, C_sum]
    exact path_difference (n+1) x

/-- Padding lets us require any fixed lower bound on the common order. -/
theorem connect (a : Realizes f) (m : ℕ) :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V) (H : SimpleGraph W),
      G.Connected ∧ H.Connected ∧ m ≤ Fintype.card V ∧ Fintype.card V = Fintype.card W ∧
      Nat.card G.edgeSet = Nat.card H.edgeSet ∧ ∀ x, C G x - C H x = f x := by
  obtain ⟨V, W, i, j, G, H, hn, he, h⟩ := a
  refine ⟨_, _, inferInstance, inferInstance, cone (G ⊕g pathGraph m), cone (H ⊕g pathGraph m),
    cone_connected _, cone_connected _, ?_, ?_, ?_, fun x => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, hn]
  · simp only [cone_edges, edges_sum, Fintype.card_sum, hn, he]
  · simp only [C_cone, C_sum, Fintype.card_sum, hn]
    rw [← h x]
    ring

end Realizes

def value (P : ℤ[X]) (x : ℝ) : ℝ := Polynomial.eval₂ (Int.castRingHom ℝ) x P

theorem realize (P : ℤ[X]) : Realizes (fun x => x^3 * value P x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa only [value, Polynomial.eval₂_add, mul_add] using hp.add hq
  | monomial n z =>
    have he : (fun x : ℝ => x^3 * value (Polynomial.monomial n z) x) =
        (fun x : ℝ => (z : ℝ) * x^(n+3)) := by
      funext x
      simp only [value, Polynomial.eval₂_monomial, Int.coe_castRingHom, pow_add]
      ring
    rw [he]
    exact (Realizes.power n).scale z

end Crossings
