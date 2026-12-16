import AstraLive.YoungRuns1a.Weights

namespace YoungRuns1a

inductive Order3
  | xyz | yzx | zxy | yxz | xzy | zyx
  deriving DecidableEq

instance : Fintype Order3 where
  elems := {.xyz, .yzx, .zxy, .yxz, .xzy, .zyx}
  complete r := by cases r <;> simp

theorem card_order3 : Fintype.card Order3 = 6 := by decide

/-- Exponents of X and Z after Y is replaced by (XZ)⁻¹.
The incoming triple has gaps a and b. -/
def freq (a b : ℤ) : Order3 → Point
  | .xyz => (a,-b)
  | .yzx => (-a-b,-a)
  | .zxy => (b,a+b)
  | .yxz => (-a,-a-b)
  | .xzy => (a+b,b)
  | .zyx => (-b,a)

def sign3 : Order3 → ℂ
  | .xyz | .yzx | .zxy => 1
  | .yxz | .xzy | .zyx => -1

theorem sign3_norm (r : Order3) : ‖sign3 r‖ = 1 := by cases r <;> simp [sign3]

def hiFreq (k : Point) := max (max k.1 k.2) 0
def loFreq (k : Point) := min (min k.1 k.2) 0
def midFreq (k : Point) := k.1 + k.2 - hiFreq k - loFreq k

def gaps (k : Point) : Point := (hiFreq k - midFreq k, midFreq k - loFreq k)

theorem gaps_freq {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (r : Order3) :
    gaps (freq a b r) = (a,b) := by
  cases r <;> ext <;> simp only [gaps, midFreq, hiFreq, loFreq, freq] <;> omega

theorem freq_injective {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (freq a b) := by
  intro r s h
  cases r <;> cases s <;> simp only [freq, Prod.mk.injEq] at h <;> first | rfl | omega

theorem fixed_order_injective (r : Order3) :
    Function.Injective (fun p : Point => freq p.1 p.2 r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases r <;> simp only [freq, Prod.mk.injEq] at h ⊢ <;> omega

theorem gap_bound (k l : Point) :
    radius (gaps k - gaps l) ≤ 11 * radius (k-l) := by
  let D := |k.1 - l.1| + |k.2 - l.2|
  have h₁ : |hiFreq k - hiFreq l| ≤ D := by
    simp only [hiFreq, D, abs_eq_max_neg]; omega
  have h₂ : |loFreq k - loFreq l| ≤ D := by
    simp only [loFreq, D, abs_eq_max_neg]; omega
  have h₃ : |midFreq k - midFreq l| ≤ 3*D := by
    simp only [midFreq, D, abs_eq_max_neg] at h₁ h₂ ⊢
    omega
  have hs : (1:ℤ) + |(gaps k).1-(gaps l).1| + |(gaps k).2-(gaps l).2| ≤
      11 * (1 + |k.1-l.1| + |k.2-l.2|) := by
    simp only [gaps, D, abs_eq_max_neg] at h₁ h₂ h₃ ⊢
    omega
  simp only [radius, Prod.fst_sub, Prod.snd_sub, Int.norm_eq_abs]
  exact_mod_cast hs

def strictFreq (p : ℕ × ℕ) (r : Order3) := freq ((p.1 : ℤ)+1) ((p.2 : ℤ)+1) r

theorem strict_injective : Function.Injective
    (fun p : (ℕ × ℕ) × Order3 => strictFreq p.1 p.2) := by
  rintro ⟨⟨a,b⟩,r⟩ ⟨⟨c,d⟩,s⟩ h
  change freq ((a:ℤ)+1) ((b:ℤ)+1) r = freq ((c:ℤ)+1) ((d:ℤ)+1) s at h
  have he := congrArg gaps h
  rw [gaps_freq (by omega) (by omega), gaps_freq (by omega) (by omega), Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ : a = c ∧ b = d := by omega
  rw [freq_injective (by omega) (by omega) h]

end YoungRuns1a
