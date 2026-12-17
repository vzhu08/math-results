import AstraLive.Construct
import AstraLive.Complete
import AstraLive.Extract
import AstraLive.Principal

namespace Prescribed

theorem factor_iff {X Y D : Type} [Fintype X] [Fintype Y] [Fintype D]
    [DecidableEq D] [Nonempty D] (I : X → Y → ℕ) :
    Solvable D I ↔ Cover D I := ⟨extract, construct⟩

end Prescribed
