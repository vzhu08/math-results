import AstraLive.Counts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a block boundary, E carries a pending factor of two when the
number of singletons is odd. We retain only the common factor in a tail. -/

namespace Spine

structure State where
  p : ℕ × ℕ
  n : ℕ
  b : ℕ

namespace State

def initial : State := ⟨(1,1), 0, 0⟩
def put (s : State) (a i : ℕ) : State := ⟨step a s.p, s.n+(a+1), s.b+i⟩
def bare (s : State) := s.put 0 0

/-- The four complete block types. An index i represents a positive letter i+1. -/
def triple (s : State) := s.bare.bare.bare
def single (s : State) (i : ℕ) := s.put (i+1) 1
def short (s : State) (i : ℕ) := s.bare.put (i+1) 0
def long (s : State) (i : ℕ) := s.bare.bare.put (i+1) 0

structure Valid (s : State) : Prop where
  pos : 0 < s.p.1
  le : s.p.2 ≤ s.p.1
  lower : s.p.1 ≤ 2 * s.p.2
  cap : s.p.1 ≤ 2^s.n

structure Sound (s : State) : Prop extends Valid s where
  dt : 2^(s.b/2) ∣ s.p.1
  de : 2^(s.b/2) ∣ s.p.2

structure Ready (s : State) : Prop extends Sound s where
  extra : 2^((s.b+1)/2) ∣ s.p.2

variable {s : State}

theorem initial_ready : initial.Ready := by
  constructor
  · constructor
    · constructor <;> simp [initial]
    · simp [initial]
    · simp [initial]
  · simp [initial]

theorem Valid.inc (h : s.Valid) (a i : ℕ) : s.p.1 < (s.put a i).p.1 := by
  have h1 : s.p.1 ≤ 2^a * s.p.1 := Nat.le_mul_of_pos_left _ (by positivity)
  change s.p.1 < 2^a * s.p.1 + s.p.2
  have hl := h.lower
  have hp := h.pos
  omega

theorem Valid.put (h : s.Valid) (a i : ℕ) : (s.put a i).Valid := by
  have h1 : s.p.1 ≤ 2^a * s.p.1 := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 := h.le
  constructor
  · exact h.pos.trans (h.inc a i)
  · exact Nat.le_add_right _ _
  · change 2^a * s.p.1 + s.p.2 ≤ 2 * (2^a * s.p.1)
    omega
  · change 2^a * s.p.1 + s.p.2 ≤ 2^(s.n+(a+1))
    calc
      _ ≤ 2 * (2^a * s.p.1) := by omega
      _ ≤ 2 * (2^a * 2^s.n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.cap)
      _ = _ := by rw [pow_add, pow_succ]; ring

theorem Sound.put (h : s.Sound) (a : ℕ) : (s.put a 0).Sound := by
  have hd := dvd_mul_of_dvd_right h.dt (2^a)
  exact ⟨h.toValid.put _ _, dvd_add hd h.de, hd⟩

theorem Sound.bare (h : s.Sound) : s.bare.Sound := h.put 0

private theorem gain {t b : ℕ} (h : 2^(b/2) ∣ t) (i : ℕ) :
    2^(b/2+1) ∣ 2^(i+1)*t := by
  rw [pow_succ, pow_succ, mul_comm (2^i), mul_comm (2^(b/2)), mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right h _)

theorem Sound.positive (h : s.Sound) (i : ℕ) : (s.put (i+1) 0).Ready := by
  refine ⟨h.put _, ?_⟩
  exact dvd_trans (pow_dvd_pow 2 (show (s.b+1)/2 ≤ s.b/2+1 by omega)) (gain h.dt i)

theorem Ready.short (h : s.Ready) (i : ℕ) : (s.short i).Ready :=
  h.toSound.bare.positive i

theorem Ready.long (h : s.Ready) (i : ℕ) : (s.long i).Ready :=
  h.toSound.bare.bare.positive i

theorem Ready.single (h : s.Ready) (i : ℕ) : (s.single i).Ready := by
  have hg := gain h.dt i
  have hd := dvd_trans (pow_dvd_pow 2 (show (s.b+1)/2 ≤ s.b/2+1 by omega)) hg
  refine ⟨⟨h.toValid.put _ _, dvd_add hd h.extra, hd⟩, ?_⟩
  exact dvd_trans (pow_dvd_pow 2 (show (s.b+1+1)/2 ≤ s.b/2+1 by omega)) hg

theorem Ready.triple (h : s.Ready) : s.triple.Ready := by
  refine ⟨h.toSound.bare.bare.bare, ?_⟩
  have hd : 2^((s.b+1)/2) ∣ 2*s.p.1 :=
    dvd_trans (pow_dvd_pow 2 (show (s.b+1)/2 ≤ s.b/2+1 by omega))
      (by simpa using gain h.dt 0)
  have ht : s.triple.p.2 = 2*s.p.1+s.p.2 := by
    simp only [State.triple, State.bare, State.put, step, pow_zero, one_mul]
    ring
  rw [ht]
  exact dvd_add hd h.extra

end State
end Spine
