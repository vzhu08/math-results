import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Basic

namespace AdjProducts

def interior (n : ℕ) : List ℤ :=
  (List.range (n - 1)).map (fun t : ℕ => (t : ℤ) + 1)

def pathSum (w : ℤ → ℤ → ℤ) (a b : ℤ) : List ℤ → ℤ
  | [] => w a b
  | c :: xs => w a c + pathSum w c b xs

def score (a b : ℤ) (xs : List ℤ) : ℤ :=
  pathSum (fun u v => u * v) a b xs

end AdjProducts
