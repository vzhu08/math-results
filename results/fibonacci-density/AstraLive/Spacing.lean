import AstraLive.Labels
import AstraLive.Incidence

namespace FibSums.Lacunary

open Finset
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

/-- At gap zero both copies use the sum, since zero differences are excluded. -/
def line (u : ℕ → ℝ) (a : ℕ) (b : Bool) (i : ℕ) :=
  if b = true ∧ 0 < a then u (i+a) - u i else u (i+a) + u i

private theorem brackets (p : Scale q) (h : Growth u q) (a : ℕ) (b : Bool) (i : ℕ) :
    p.c * u (i+a) ≤ line u a b i ∧ line u a b i ≤ 2 * u (i+a) := by
  unfold line
  split
  next he =>
    exact ⟨low p h (by omega),by linarith [(h i).1,(h (i+a)).1]⟩
  have h₁ : 0 < 1-p.c := by nlinarith [p.margin,p.growth,p.small]
  have h₂ := mul_pos h₁ (h (i+a)).1
  have h₃ := (monotone p h).monotone (Nat.le_add_right i a)
  constructor <;> linarith [(h i).1]

theorem spacing (p : Scale q) :
    ∃ m : ℕ, 0 < m ∧ ∀ u, Growth u q → ∀ a b r,
      Growth (fun n => line u a b (m*n+r)) 2 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4/p.c) p.growth
  have hck : 4 < p.c*q^k := by rw [mul_comm]; exact (div_lt_iff₀ p.pos).mp hk
  refine ⟨k+1,by omega,fun u h a b r n => ?_⟩
  let i := (k+1)*n+r
  let j := (k+1)*(n+1)+r
  have hb := brackets p h a b i
  have pos := (h (i+a)).1
  refine ⟨(mul_pos p.pos pos).trans_le hb.1,?_⟩
  have he : i+a+k ≤ j+a := by unfold i j; rw [Nat.mul_succ]; omega
  have hu := (grow p h (i+a) k).trans ((monotone p h).monotone he)
  have he' := mul_le_mul_of_nonneg_left hu p.pos.le
  have h₄ := mul_lt_mul_of_pos_right hck pos
  rw [mul_assoc] at h₄
  change 2 * line u a b i ≤ line u a b j
  linarith [(brackets p h a b j).1]

abbrev Bands (K m : ℕ) := Fin K × Bool × Fin m

def band {K m : ℕ} (u : ℕ → ℝ) (w : Bands K m) (n : ℕ) :=
  line u w.1.val w.2.1 (m*n+w.2.2.val)

theorem covered {K m : ℕ} (hm : 0 < m) (d : ℝ) (hd : d ∈ close u K) :
    ∃ w : Bands K m, d ∈ Set.range (band u w) := by
  obtain ⟨i,j,hij,hk,he⟩ := hd
  let a : Fin K := ⟨j-i,by omega⟩
  let r : Fin m := ⟨i%m,Nat.mod_lt _ hm⟩
  have hi : m*(i/m)+r.val = i := Nat.div_add_mod i m
  have hj : i+a.val = j := by dsimp [a]; omega
  rcases he with he|⟨hl,he⟩
  · exact ⟨(a,false,r),i/m,by simp [band,hi,line,hj,he]⟩
  have ha : 0 < a.val := by dsimp [a]; omega
  exact ⟨(a,true,r),i/m,by simp [band,hi,line,hj,ha,he]⟩

end
end FibSums.Lacunary
