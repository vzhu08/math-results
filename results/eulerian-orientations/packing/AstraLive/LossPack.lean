import AstraLive.AxisPack
import AstraLive.Wr
import AstraLive.Asym

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
variable {r : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]
open Filter

private theorem apply_upper (ε s q u : ℝ) (he : 0 < ε) (hu : 0 ≤ u)
    (a : π * (exp s * q) ≤ u * angle 0 (s+ε/2))
    (b : exp (-(s+ε/2)) * angle 0 (s+ε/2) * √(2*π*(s+ε/2)) ≤ (1+ε/2)*π) :
    q * √(2*π*s) ≤ exp ε * u := by
  let x := s+ε/2
  have i : √(2*π*s) ≤ √(2*π*x) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by unfold x; linarith) (by positivity))
  have j := mul_le_mul_of_nonneg_right a (sqrt_nonneg (2*π*s))
  have z : π * (exp s * q) * √(2*π*s) ≤ (u * angle 0 x) * √(2*π*x) :=
    j.trans (mul_le_mul_of_nonneg_left i (mul_nonneg hu (angle_pos x).le))
  have w := mul_le_mul_of_nonneg_left z (exp_pos (-x)).le
  have h : π * (exp (-ε/2) * (q * √(2*π*s))) ≤ u * (exp (ε/2) * π) := by
    calc
      _ = exp (-x) * (π * (exp s * q) * √(2*π*s)) := by
        rw [show -ε/2 = -x+s by unfold x; ring,exp_add]; ring
      _ ≤ _ := w
      _ = u * (exp (-x) * angle 0 x * √(2*π*x)) := by ring
      _ ≤ u * ((1+ε/2)*π) := mul_le_mul_of_nonneg_left b hu
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp _) pi_pos.le) hu
  apply le_of_mul_le_mul_left _ (mul_pos pi_pos (exp_pos (-ε/2)))
  rw [mul_assoc π]
  apply h.trans
  rw [show ε/2 = -ε/2 + ε by ring,exp_add]
  exact le_of_eq (by ring)

theorem penalized_pack (hr : 2 ≤ r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ e : Pairing (Port V r), Q e 0 ≤ (n : ℝ) * (1 + (n:ℝ)*(2*(r:ℝ))) ^ (⌈(log n)^2⌉₊ : ℕ) →
        Q e (R/n) * √(π*r*R) ≤ exp ε * Q e 0 := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have big : Tendsto (fun R : ℝ => r*R/2 + ε/2) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (2*b/r)).mono fun R h => by
      have := (div_le_iff₀ hr').mp h
      change b ≤ (r:ℝ)*R/2 + ε/2
      linarith
  filter_upwards [eventually_gt_atTop 0,big.eventually (bessel_upper (ε/2) (by positivity))]
    with R hR hb
  let S := (r:ℝ)*R/2
  have hs : 0 < S := by unfold S; positivity
  let δ := ε/(2*S)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [differential_pack hr δ S hd,eventually_gt_atTop 0] with n df hn
  intro V _ hv e hq
  obtain ⟨E,hE,f,hf⟩ := PortLink.layout e
  have z := compare (chi f) (chi₁ f) (chi₂ f) (1+δ) S hs.le
    (fun x => (pair_diff f x).1) (fun x => (pair_diff f x).2)
    (df V E hv e f hf hq)
  have eq : (1+δ)*S = S+ε/2 := by unfold δ; field_simp
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hχ : chi f S = exp S * Q e (R/n) := by
    rw [chi,edge_Z e f hf,port_count f,hv,Nat.cast_mul,
      mul_div_cancel₀ _ (mul_pos hr' np).ne']
    have x : 2*(S/((r:ℝ)*n)) = R/n := by unfold S; field_simp
    rw [x]
  have ho : chi f 0 = Q e 0 := by rw [chi,edge_Z e f hf]; simp
  have pos : 0 ≤ Q e 0 := by
    rw [Q]
    exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
      (Nat.cast_nonneg _)
  rw [hχ,ho,eq] at z
  rw [show π*r*R = 2*π*S by unfold S; ring]
  exact apply_upper _ S _ _ he pos z hb



end PortField
end
