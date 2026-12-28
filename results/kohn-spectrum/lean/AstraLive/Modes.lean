import AstraLive.Mass
import Mathlib.GroupTheory.OrderOfElement

namespace Kohn

inductive Modes (K : ℕ) : (ℕ → ℕ → ℂ) → (Bool → ℂ → ℂ → ℂ) → Prop where
  | atom (A B C D : ℂ) (ha : A^K = 1) (hb : B^K = 1) (he : orderOf A = orderOf B) :
    Modes K (fun a b => (C + ((a : ℂ) + (b : ℂ))*D) * A^a * B^b)
      (fun q x y => if A = x ∧ B = y⁻¹ then (if q then D else C) else 0)
  | add {f g m n} (h : Modes K f m) (k : Modes K g n) :
    Modes K (fun a b => f a b + g a b) (fun q x y => m q x y + n q x y)
  | scale (c : ℂ) {f m} (h : Modes K f m) :
    Modes K (fun a b => c * f a b) (fun q x y => c * m q x y)
  | zero : Modes K (fun _ _ => 0) (fun _ _ _ => 0)

noncomputable def single (w v : ℂ) (a b : ℕ) : ℂ :=
  if w = v then ((a : ℂ) + (b : ℂ)) * w⁻¹ * w^a * (w⁻¹)^b
  else (w^a * (v⁻¹)^b - v^a * (w⁻¹)^b) / (w-v)

noncomputable def wave (k t : ℕ) (z : ℂ) (a b : ℕ) : ℂ :=
  (∑ i ∈ Finset.range k, single (z^i) ((z^i)^t) a b) / (k : ℂ)

end Kohn
