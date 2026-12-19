import Std

namespace CatchUpCertificate

-- The first counter seeds the maximum, so every candidate is a legal pick.
def bestOn (f : Nat → Int) : Nat → List Nat → Int
  | x, [] => f x
  | x, y :: ys => max (f x) (bestOn f y ys)

-- A strict shortfall retains the turn. Equality also passes the turn.
def pickValue (cont : List Nat → Nat → Int) (s : List Nat)
    (d x : Nat) : Int :=
  if x < d then
    cont (s.erase x) (d - x)
  else
    -(cont (s.erase x) (x - d))

def step (cont : List Nat → Nat → Int) : List Nat → Nat → Int
  | [], d => -(Int.ofNat d)
  | x :: xs, d => bestOn (pickValue cont (x :: xs) d) x xs

def play : Nat → List Nat → Nat → Int
  | 0 => fun _ d => -(Int.ofNat d)
  | n + 1 => step (play n)

def V (s : List Nat) (d : Nat) : Int :=
  play s.length s d

private theorem bestOn_congr {f g : Nat → Int} (x : Nat) (xs : List Nat)
    (h : ∀ y ∈ x :: xs, f y = g y) :
    bestOn f x xs = bestOn g x xs := by
  induction xs generalizing x with
  | nil => exact h x (by simp)
  | cons y ys ih =>
      have ht : ∀ z ∈ y :: ys, f z = g z :=
        fun z hz => h z (List.mem_cons.mpr (Or.inr hz))
      change max (f x) (bestOn f y ys) = max (g x) (bestOn g y ys)
      rw [h x (by simp), ih y ht]

theorem V_nil (d : Nat) : V [] d = -(Int.ofNat d) := rfl

-- Every legal pick removes exactly one counter, so the recursive fuel
-- agrees with the length of the remaining position.
theorem V_cons (x : Nat) (xs : List Nat) (d : Nat) :
    V (x :: xs) d = bestOn (pickValue V (x :: xs) d) x xs := by
  change bestOn (pickValue (play xs.length) (x :: xs) d) x xs = _
  apply bestOn_congr
  intro y hy
  have hlen : ((x :: xs).erase y).length = xs.length := by
    simpa using List.length_erase_of_mem hy
  simp only [pickValue, V, hlen]

def H : List Nat := [14, 16, 17, 33, 35, 38, 48]

def twiceH : List Nat := H.map (fun x => 2 * x)

end CatchUpCertificate
