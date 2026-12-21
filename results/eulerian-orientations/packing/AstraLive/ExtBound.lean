import Mathlib.Analysis.SpecialFunctions.Exponential
import AstraLive.Grow

open Filter
noncomputable section
open scoped Classical
open CircuitPorts Finset
namespace PortLink

variable {V : Type} [Fintype V] {r : ℕ}

def extension_sum (e : Pairing (Port V r)) (L K B : ℕ) (x : ℝ) (c : Port V r → Bool) :=
  ∑ d : {d // Extension e L K B c d}, x ^ (verts d.val).card

theorem exp_tail (s : ℝ) (hs : 0 ≤ s) (K : ℕ) :
    Real.exp s - Real.exp (2*s) / 2^K ≤
      ∑ j ∈ range (K+1), s^j / (Nat.factorial j : ℝ) := by
  have hseries (t : ℝ) :
      HasSum (fun j : ℕ => t^j / (Nat.factorial j : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable t).hasSum
  have htwo : (0 : ℝ) < 2 := zero_lt_two
  rw [sub_le_iff_le_add]
  refine le_of_tendsto (hseries s).tendsto_sum_nat ?_
  refine eventually_atTop.2 ⟨K + 1, fun n hn => ?_⟩
  rw [← Finset.sum_range_add_sum_Ico (fun j => s^j / (Nat.factorial j : ℝ)) hn]
  refine add_le_add le_rfl ?_
  rw [le_div_iff₀ (pow_pos htwo K), Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Ico (K+1) n, (2*s)^j / (Nat.factorial j : ℝ) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hkj : K ≤ j := (Nat.le_succ K).trans (Finset.mem_Ico.mp hj).1
      rw [mul_pow, mul_div_assoc, mul_comm (s^j / (Nat.factorial j : ℝ))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkj)
        (div_nonneg (pow_nonneg hs j) (Nat.cast_nonneg _))
    _ ≤ Real.exp (2*s) := by
      rw [← (hseries (2*s)).tsum_eq]
      exact (hseries (2*s)).summable.sum_le_tsum _ (fun j _ =>
        div_nonneg (pow_nonneg (mul_nonneg htwo.le hs) j) (Nat.cast_nonneg _))


private theorem bank_lower (e : Pairing (Port V r)) (U : Finset V) (L K B : ℕ)
    (x δ s : ℝ) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hl : ∀ i, loadAt e U B x i ≤ δ)
    (h : s + K*(B:ℝ)*δ ≤ stock e U L B x)
    (j : ℕ) (hj : j ≤ K) :
    s^j / (Nat.factorial j : ℝ) ≤ bank e U L B x j := by
  induction j with
  | zero =>
    let c := fun _ : Port V r => false
    have hp : pieces e c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨_,hs,hle⟩ := mem_filter.mp hd
      obtain ⟨p,hp⟩ := hs.2.1
      exact Bool.false_ne_true (Bool.le_iff_imp.mp (hle p) hp)
    have hem : c ∈ family e U L B 0 := by
      refine mem_filter.mpr ⟨mem_univ _,⟨fun _ => rfl,fun _ => Or.inl (fun _ => rfl)⟩,
        by rw [hp,card_empty],by rw [hp]; exact empty_subset _⟩
    have hv : verts c = ∅ := by simp [verts,c]
    have h₀ := single_le_sum (f := fun d => x^(verts d).card)
      (fun _ _ => pow_nonneg hx _) hem
    simpa [bank,hv] using h₀
  | succ j ih =>
    have hj' : j ≤ K := by omega
    have he : s ≤ stock e U L B x - j*(B:ℝ)*δ := by
      apply le_sub_iff_add_le.mpr
      refine le_trans ?_ h
      gcongr
    have step := (mul_le_mul he (ih hj') (by positivity)
      (hs.trans he)).trans (grow e U L B j x δ hx hδ hl)
    have hi : 0 < (Nat.factorial j : ℝ) := by exact_mod_cast Nat.factorial_pos j
    rw [show s^(j+1) / (Nat.factorial (j+1) : ℝ) =
        s * (s^j / (Nat.factorial j : ℝ)) / ((j:ℝ)+1) by
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (bank _ _ _ _ _ _)]
    exact step

theorem extension_bound (e : Pairing (Port V r)) (U : Finset V) (L K B : ℕ)
    (x δ s : ℝ) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hl : ∀ i, loadAt e U B x i ≤ δ)
    (h : s + K*(B:ℝ)*δ ≤ stock e U L B x)
    (c : Port V r → Bool) (hc : Disjoint (verts c) U) :
    Real.exp s - Real.exp (2*s) / 2^K ≤ extension_sum e L K B x c := by
  let E := univ.filter (Extension e L K B c)
  have mem (d) : d ∈ E ↔ Extension e L K B c d := by simp [E]
  have count (d) (hd : d ∈ E) : (pieces e d).card ∈ range (K+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((mem d).mp hd).1.2.1)
  unfold extension_sum
  rw [← sum_subtype E mem (fun d => x ^ (verts d).card),
    ← sum_fiberwise_of_maps_to (g := fun d => (pieces e d).card) count]
  refine (exp_tail s hs K).trans (sum_le_sum ?_)
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (bank_lower e U L K B x δ s hx hδ hs hl h j hj').trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => pow_nonneg hx _)
  intro d hd
  obtain ⟨_,hp,hn,hs'⟩ := mem_filter.mp hd
  have qual (u) (hu : u ∈ pieces e d) :
      verts u ⊆ U ∧ (verts u).card ≤ B ∧ L < (verts u).card := by
    obtain ⟨hu',hl'⟩ := mem_filter.mp (hs' hu)
    exact ⟨(mem_filter.mp hu').2.2.1,(mem_filter.mp hu').2.2.2,hl'⟩
  refine mem_filter.mpr ⟨(mem d).mpr ⟨⟨hp,hn.le.trans hj',fun u hu =>
      (qual u hu).2.1⟩,?_,fun u hu => (qual u hu).2.2⟩,hn⟩
  refine Disjoint.mono_right ?_ hc
  intro i hi
  obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
  obtain ⟨u,hu,hu'⟩ := cover_piece e hp (i,k) hk
  exact (qual u hu).1 (mem_filter.mpr ⟨mem_univ _,k,hu'⟩)

end PortLink
