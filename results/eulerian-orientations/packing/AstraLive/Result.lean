import AstraLive.MarkPack
import AstraLive.LossPack
import AstraLive.CutPack
import AstraLive.Close

noncomputable section
open scoped Classical
open CircuitPorts Finset Real Filter
namespace PortField

private theorem cap_mono {V : Type} [Fintype V] {r : ℕ} (e : Pairing (Port V r))
    {m x l u : ℕ} (hm : m ≤ x) (hl : l ≤ u) :
    packMean e m l ≤ packMean e x u := by
  unfold packMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun s _ => Nat.cast_le.mpr ?_
  let inc : {c // Capped e s m l c} → {c // Capped e s x u c} :=
    fun c => ⟨c.val, c.property.1, c.property.2.1.trans hm,
      fun a h => (c.property.2.2 a h).trans (Nat.cast_le.mpr hl)⟩
  apply Nat.card_le_card_of_injective inc
  intro a b h
  have eq := congrArg Subtype.val h
  exact Subtype.ext eq

private theorem round_cost (L : ℕ) (δ : ℝ) (hl : 2 ≤ (L:ℝ)) (hδ : 0 < δ)
    (hlarge : 2 ≤ δ * L) :
    log (2 * ((L / 2 + 1 : ℕ) : ℝ)) ≤ log (2 * (⌈(L:ℝ)/2⌉₊:ℝ)) + δ := by
  have hq : (L : ℝ) / 2 ≤ (⌈(L:ℝ)/2⌉₊:ℝ) := Nat.le_ceil _
  have hp : 0 < 2 * (⌈(L:ℝ)/2⌉₊:ℝ) := by linarith
  have hn : (2 : ℝ) * ((L / 2 + 1 : ℕ) : ℝ) ≤ L + 2 := by
    exact_mod_cast (show 2 * (L / 2 + 1) ≤ L + 2 by omega)
  rw [← log_exp δ, ← log_mul hp.ne' (exp_pos _).ne']
  apply log_le_log (by positivity)
  calc
    _ ≤ (L : ℝ) + 2 := hn
    _ ≤ (L : ℝ) * (δ + 1) := by linarith
    _ ≤ _ := mul_le_mul (by linarith) (add_one_le_exp δ) (by positivity) hp.le

theorem uniform_packing (d : ℕ) (heven : Even d) (hd : 4 ≤ d) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∀ e : Pairing (Port V (d/2)),
        let M := ⌈(log n)^2⌉₊
        let L := PortScale.tenth n
        (1-ε) * exp (-eulerMascheroniConstant/2) * √(π*d*n/(2*L)) *
            (∑ c : {c // EdgeCaps e M L c},
              (1 / ((2 : ℝ) * (d/2 : ℕ) - 1)) ^ (verts c.val).card) ≤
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
    ((PortScale.marked_pack r hr (δ/2) (half_pos hδ)).and (penalized_pack hr δ hδ))).exists
  obtain ⟨length,cuts⟩ := PortScale.packing_cuts
  rw [← eventually_atTop]
  filter_upwards [mark,loss,cuts,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (π*r)),
    length.eventually (eventually_ge_atTop 2),length.eventually (eventually_ge_atTop (2/δ))]
    with n hm hl hc hn hπ hl2 hbig
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  intro V _ hv e M L
  let A := L/2 + 1
  let P := packMean e M L
  have p : 0 < P := zero_lt_one.trans_le (PortScale.pack_one e M L (by linarith))
  have ub : P ≤ (1 + (n:ℝ) * (2 * (r:ℝ))) ^ M := by
    have aux := PortLink.cap_upper e M L
    rw [hv] at aux
    exact aux
  have hb : 2 ≤ δ * (L:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp hbig
  have hm' : exp ((log n - log R - log (2*(⌈(L:ℝ)/2⌉₊:ℝ)) -
      eulerMascheroniConstant)/2 - δ) ≤ Q e (R/n) / P := by
    rw [le_div_iff₀ p, mul_comm]
    apply le_trans _ (hm V hv e A hc.2.1 hc.2.2)
    apply mul_le_mul (cap_mono e hc.1 (show L ≤ 2*A-1 by unfold A; omega))
      _ (exp_pos _).le (p.le.trans (cap_mono e hc.1 (show L ≤ 2*A-1 by unfold A; omega)))
    apply exp_le_exp.mpr
    unfold A
    linarith only [round_cost L δ hl2 hδ hb]
  have hl' : Q e 0 / P ≤ n → Q e (R/n) / P * √(π*r*R) ≤ exp δ * (Q e 0 / P) := by
    intro hq
    have le := ((div_le_iff₀ p).mp hq).trans (mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg n))
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hl V hv e le) p.le
  have h := combine (r:ℝ) n (L/2) R δ (Q e (R/n)/P) (Q e 0/P)
    (by linarith) (Nat.cast_pos.mpr hn) hR hδ (by linarith)
    (by linarith only [hb]) hπ hm' hl'
  have hfinal := (le_div_iff₀ p).mp h
  rw [← orientation_Q e,hv,show 3*δ = ε by unfold δ; ring] at hfinal
  rw [← capped_expansion, Nat.cast_mul, Nat.cast_ofNat,
    show π*(2*(r:ℝ))*n/(2*L) = π*r*n/(2*((L:ℝ)/2)) by ring]
  exact hfinal

end PortField
end
