import AstraLive.Prune
import AstraLive.Interval
import AstraLive.TrJoined

noncomputable section
open scoped Classical
open CircuitPorts PortSpectrum PortInterval Finset
namespace PortLink

variable {V P : Type} [Fintype V] [Fintype P] {r : ℕ}

omit [Fintype V] in
theorem group_walks (v : P → V) (g : Equiv.Perm P) (q z : ℝ)
    (L B K T : ℕ) (hL : L+1 = 2*K) (hB : B+1 = 2*T) :
    (∑ j ∈ Ico (2*K) (2*T), ((walks v g j).card : ℝ) * ((q⁻¹)^j / (2 * (j:ℝ)) * z^j)) =
    ∑ l ∈ (circuits v g B).filter (fun l => L < l.length), cycWeight q l * z^l.length := by
  let C := (circuits v g B).filter (fun l => L < l.length)
  have hm (l) (hl : l ∈ C) : l.length ∈ Ico (2*K) (2*T) := by
    obtain ⟨hc,h⟩ := mem_filter.mp hl
    have hb := (mem_upto B l).mp (mem_filter.mp hc).1
    exact mem_Ico.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to (s := C) (g := List.length) hm]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  have same : C.filter (fun l => l.length = j) = walks v g j := by
    ext l
    simp only [C,circuits,walks,mem_filter,mem_words,mem_upto]
    exact ⟨fun ⟨⟨⟨_,hc⟩,_⟩,he⟩ => ⟨he,hc⟩,fun ⟨he,hc⟩ => ⟨⟨⟨by omega,hc⟩,by omega⟩,he⟩⟩
  rw [same]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro l hl
  have he := (mem_words _ _).mp (mem_filter.mp hl).1
  unfold cycWeight weight
  rw [he]

private theorem trace_count (v : P → V) (g : Equiv.Perm P)
    (hi : Function.Involutive g) (a q c : ℝ) (ha : 1 < a)
    (hn : 0 < Fintype.card V) (hab : (a+1)*Fintype.card V ≤ (Fintype.card P : ℝ))
    (hq : 0 ≤ q) (deg : ∀ i, (degree v i : ℝ) ≤ q+1)
    (h₁ : 0 ≤ c) (h₂ : c*q ≤ 1) (k : ℕ) (hk : 0 < k) :
    a^(2*k) + c*a^(2*k+1) - (Fintype.card P : ℝ)*(2*q^k) ≤
      (walks v g (2*k)).card + c*(walks v g (2*k+1)).card := by
  have eq (j : ℕ) (hj : 0 < j) : (nb v g ^ j).trace.re =
      ((walks v g j).card : ℝ) := by
    cases j with
    | zero => omega
    | succ j => rw [walk_trace]; simp
  have ht := trace_pair v g hi a q c ha hn hab hq deg h₁ h₂ k hk
  rw [eq _ (by omega), eq _ (by omega)] at ht
  exact ht

theorem supply (e : Pairing (Port V r)) (F : Finset V) (L B K T : ℕ)
    (hL : L+1 = 2*K) (hB : B+1 = 2*T) (hK : 0 < K) (hT : K ≤ T)
    (q a z δ : ℝ) (hd : q+1 = (2:ℝ)*r) (hq : 3 ≤ q) (ha : 1 < a) (haq : a ≤ q)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hδ : 0 < δ) (hsmall : 8 * δ * B ≤ 1)
    (hn : 0 < Fintype.card V)
    (hdel : 2*(q+1)*(F.card*δ + stock e univ 0 B q⁻¹) ≤
      (q-a)*Fintype.card V*δ) :
    ∃ U : Finset V, U ⊆ Fᶜ ∧ (∀ i, loadAt e U B q⁻¹ i ≤ δ) ∧
      (∑ j ∈ Ico (2*K) (2*T), z^j / (2 * (j:ℝ))) ≤
        stock e U L B (q⁻¹*z) + 8*δ*B*stock e univ 0 B q⁻¹ +
        (T-K : ℝ)*(1-a/q) + (Fintype.card V : ℝ)*(q+1)/K*(q⁻¹)^K := by
  have hq' : 0 < q := by linarith
  obtain ⟨U,hU,hc,hl⟩ := prune e F B q⁻¹ δ (by positivity) hδ.le
  refine ⟨U,hU,hl,?_⟩
  have stock0 : 0 ≤ stock e U 0 B q⁻¹ := sum_nonneg (fun _ _ => by positivity)
  obtain ⟨hcard,hf,g,hg⟩ := retained e U
  let f := inclusion e U
  have hi : Function.Involutive g := fun p => f.injective (by
    change inclusion e U _ = inclusion e U _
    rw [hg,hg,e.inv])
  let n : ℝ := Fintype.card V
  let b : ℝ := Fintype.card ↥(kept e U)
  have hab : (a+1) * n ≤ b := by
    have del : 2*(q+1)*Uᶜ.card ≤ (q-a)*n := by
      apply le_of_mul_le_mul_right _ hδ
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right stock0).trans hc)
        (by positivity : 0 ≤ 2*(q+1))).trans hdel
    have bound : n * (q+1) ≤ b + 2 * Uᶜ.card * (q+1) := by
      rw [hd]
      unfold n b
      rw [Fintype.card_coe]
      exact_mod_cast hcard
    linarith only [del,bound]
  have deg (i : V) : (degree (site f) i : ℝ) ≤ q + 1 := by
    rw [hd]
    have h := card_le_card_of_injOn (s := univ.filter fun p => site f p = i)
      (t := (univ : Finset (Slot r))) (fun p => (f p).2) (fun _ _ => mem_univ _)
      (fun p hp y hy he => f.injective (Prod.ext
        ((mem_filter.mp hp).2.trans (mem_filter.mp hy).2.symm) he))
    simp at h
    unfold degree
    exact_mod_cast h
  have tr (c : ℝ) (h₁ : 0 ≤ c) (h₂ : c*q ≤ 1) (k : ℕ) (hk : 0 < k) :
      a^(2*k) + c*a^(2*k+1) - b*(2*q^k) ≤
        (walks (site f) g (2*k)).card + c*(walks (site f) g (2*k+1)).card := by
    exact trace_count _ _ hi a q c ha hn hab hq'.le deg h₁ h₂ k hk
  have hb : 0 ≤ b := by unfold b; positivity
  have h := PortInterval.interval (fun j => (walks (site f) g j).card)
    q a z b hq ha haq hz hz' hb tr K T hK hT
  unfold PortInterval.term at h
  rw [group_walks _ _ q z L B K T hL hB] at h
  refine h.trans (add_le_add (add_le_add (le_trans
    (walk_gain e f g hg U hf L B q hq hd.ge δ hδ.le hsmall hl z hz hz') ?_) le_rfl) ?_)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (stock_mono e U univ (subset_univ _) 0 B q⁻¹ (by positivity)) (by positivity))
  · have up : b ≤ n * (q+1) := by
      rw [hd]
      unfold n b
      rw [Fintype.card_coe]
      have le := card_le_univ (kept e U)
      simp [Port,Slot] at le
      exact_mod_cast le
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity :
      0 ≤ b / K)).trans (mul_le_mul_of_nonneg_right (by gcongr) (by positivity))

end PortLink
