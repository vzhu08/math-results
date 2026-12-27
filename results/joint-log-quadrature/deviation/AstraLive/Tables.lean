import AstraLive.Enclosures
import AstraLive.Aggregate

namespace LogMoment.Deviation

def Tests (r s : Rule) (a N : ℕ) : Prop :=
  passes (fun i => row r s false (a+i)) N = true ∧
  passes (fun i => row r s true (a+i)) N = true

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem orig_short_tests (a N : ℕ)
    (hrange : (a = 4 ∧ N = 147) ∨ (a = 5 ∧ N = 145)) :
    Tests orig short a N := by
  rcases hrange with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    unfold Tests <;> constructor <;> decide +kernel

theorem rev_short_tests (a N : ℕ)
    (hrange : (a = 4 ∧ N = 147) ∨ (a = 5 ∧ N = 145)) :
    Tests rev short a N := by
  rcases hrange with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    unfold Tests <;> constructor <;> decide +kernel

theorem orig_corr_tests (a N : ℕ)
    (hrange : (a = 4 ∧ N = 147) ∨ (a = 5 ∧ N = 145)) :
    Tests orig corr a N := by
  rcases hrange with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    unfold Tests <;> constructor <;> decide +kernel

theorem march_corr_tests (a N : ℕ)
    (hrange : (a = 4 ∧ N = 147) ∨ (a = 5 ∧ N = 145)) :
    Tests march corr a N := by
  rcases hrange with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    unfold Tests <;> constructor <;> decide +kernel

theorem rev_corr_tests (a N : ℕ)
    (hrange : (a = 4 ∧ N = 147) ∨ (a = 5 ∧ N = 145)) :
    Tests rev corr a N := by
  rcases hrange with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    unfold Tests <;> constructor <;> decide +kernel

end LogMoment.Deviation
