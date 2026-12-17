import AstraLive.Induct
import AstraLive.Lossq
import AstraLive.Close

noncomputable section
open scoped Classical
open CircuitPorts Finset Real
namespace PortField
open Filter

theorem uniform (d : ℕ) (heven : Even d) (hd : 4 ≤ d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ e : Pairing (Port V (d/2)),
        (1-ε) * exp (-eulerMascheroniConstant/2) *
          √(π*d*n/(4*(log n / log ((d:ℝ)-1)))) ≤
        (Nat.card {u // Eulerian e u} : ℝ) /
          ((Nat.choose d (d/2) : ℝ) / 2^(d/2))^n := by
  obtain ⟨r,h⟩ := heven
  rw [← two_mul] at h
  subst d
  have hr : 2 ≤ r := by omega
  have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨R,hR,mark,loss⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((PortScale.marked r hr δ hδ).and (penalized hr δ hδ))).exists
  let t := fun n : ℕ => log n / log ((2:ℝ)*r-1)
  have ht : Tendsto t atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (log_pos (by linarith))
  rw [← eventually_atTop]
  filter_upwards [mark,loss,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (π*r)),
    ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop (1/(2*δ)))]
    with n hm hl hn hπ ht1 ht2
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  intro V _ hv e
  have hc := combine (r:ℝ) n (t n) R δ (Q e (R/n)) (Q e 0)
    (by linarith) (Nat.cast_pos.mpr hn) hR hδ ht1
    (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp ht2) hπ
    (hm V hv e) (hl V hv e)
  rw [← orientation_Q e,hv,show 3*δ = ε by unfold δ; ring] at hc
  rw [Nat.cast_mul,Nat.cast_ofNat]
  change _ * _ * √(π*(2*(r:ℝ))*n/(4*t n)) ≤ _
  rw [show π*(2*(r:ℝ))*n/(4*t n) = π*r*n/(2*t n) by ring]
  exact hc

end PortField
end
