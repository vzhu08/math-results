import AstraLive.ExposureTree

noncomputable section
namespace VertexSample
namespace ExposureAux
open Finset

variable {x c : ℝ} {m n : ℕ} {f : Obs} {G : Graph} {A V : Finset ℕ}

/-- Test the vertices in U up to the first failure. If they all succeed,
at least one additional vertex is certified in the output. -/
theorem batch (hx : 1 ≤ x) (hc : 1 ≤ c) {T U : Finset ℕ}
    (smaller : ∀ W ⊂ T, ∀ B k, k ≤ (verts (induced G B)).card →
      |row x f G B W| * c^k ≤ c^m)
    (hV : V ⊆ T) (hU : U ⊆ V) (hstop : U = ∅ → V ⊂ T)
    (hA : n ≤ (verts (induced G A)).card)
    (hnew : n+1 ≤ (verts (induced G (A ∪ U))).card) :
    |row x f G A V| * c^(n+1) ≤ ((x^U.card-1)*c + x^U.card) * c^m := by
  induction U using Finset.induction_on generalizing V A with
  | empty =>
    rw [union_empty] at hnew
    simpa using smaller V (hstop rfl) A (n+1) hnew
  | @insert i U hi ih =>
    have hiV := hU (mem_insert_self i U)
    have hW : V.erase i ⊂ T := by
      refine ⟨(erase_subset i V).trans hV, fun hz => ?_⟩
      exact notMem_erase i V (hz (hV hiV))
    have hUV : U ⊆ V.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_, hU (mem_insert_of_mem hj)⟩
      exact fun hji => hi (hji ▸ hj)
    have hpass := ih (A := insert i A) (V := V.erase i) hW.1 hUV (fun _ => hW)
      (hA.trans (card_le_card (more (subset_insert i A))))
      (by rw [insert_union, ← union_insert]; exact hnew)
    have hfail := smaller _ hW A n hA
    have hx0 := zero_le_one.trans hx
    have hc0 := zero_le_one.trans hc
    rw [← insert_erase hiV, branch (notMem_erase i V), card_insert_of_notMem hi]
    calc
      _ ≤ (|(1-x) * row x f G A (V.erase i)| +
            |x * row x f G (insert i A) (V.erase i)|) * c^(n+1) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hc0 _)
      _ = (x-1) * (|row x f G A (V.erase i)| * c^n) * c +
          x * (|row x f G (insert i A) (V.erase i)| * c^(n+1)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonpos (sub_nonpos.mpr hx),
          pow_succ c n]
        ring
      _ ≤ (x-1) * c^m * c + x * (((x^U.card-1)*c + x^U.card) * c^m) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfail (sub_nonneg.mpr hx)) hc0)
          (mul_le_mul_of_nonneg_left hpass hx0)
      _ = _ := by rw [pow_succ x]; ring

theorem estimate {r : ℕ} (hx : 1 ≤ x) (hc : 1 ≤ c)
    (hcost : (2 - x^r)*c = x^r)
    (hf : ∀ H, |f H| ≤ 1) (hm : ∀ H, m < (verts H).card → f H = 0)
    (hG : rankLE r G) (T : Finset ℕ) :
    ∀ B k, k ≤ (verts (induced G B)).card → |row x f G B T| * c^k ≤ c^m := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro B k hk
    have hc0 := zero_le_one.trans hc
    by_cases h : ∃ e ∈ G, e ⊆ B ∪ T ∧ ¬ e ⊆ B
    · obtain ⟨e, he, ht, hb⟩ := h
      have hU : e \ B ⊆ T := by
        intro i hi
        obtain ⟨hi₁, hi₂⟩ := mem_sdiff.mp hi
        exact (mem_union.mp (ht hi₁)).resolve_left hi₂
      have hne : e \ B ≠ ∅ := by
        intro hz
        exact hb (sdiff_eq_empty_iff_subset.mp hz)
      have step := batch hx hc ih (Subset.refl T) hU (fun hz => (hne hz).elim)
        hk (lt_of_le_of_lt hk (certify he hb))
      have hr : (e \ B).card ≤ r := (card_le_card sdiff_subset).trans (hG _ he)
      have hpow := pow_le_pow_right₀ hx hr
      have hcst : (x^(e \ B).card-1)*c + x^(e \ B).card ≤ c := by
        linarith only [hcost, hpow, mul_le_mul_of_nonneg_right hpow hc0]
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hc)
      rw [mul_assoc, ← pow_succ, mul_comm (c^m) c]
      exact step.trans (mul_le_mul_of_nonneg_right hcst (pow_nonneg hc0 _))
    · have fixed : ∀ S ⊆ T, induced G (B ∪ S) = induced G B := by
        intro S hs
        ext e
        simp only [induced, mem_filter]
        constructor
        · rintro ⟨he, hsub⟩
          exact ⟨he, by
            by_contra hn
            exact h ⟨e, he, hsub.trans (union_subset_union_right hs), hn⟩⟩
        · exact fun ⟨he, hsub⟩ => ⟨he, hsub.trans subset_union_left⟩
      rw [terminal fixed]
      by_cases hkm : k ≤ m
      · exact (mul_le_of_le_one_left (pow_nonneg hc0 _) (hf _)).trans
          (pow_le_pow_right₀ hc hkm)
      · rw [hm _ ((lt_of_not_ge hkm).trans_le hk), abs_zero, zero_mul]
        exact pow_nonneg hc0 _

end ExposureAux

/-- A uniform bound for the signed inverse on tests of bounded order.
The cost per successful edge is chosen to offset all possible failures. -/
theorem inverse_row (x : ℝ) (r : ℕ) (hx : 1 ≤ x) (hr : x ^ r < 2) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Obs, (∀ G, |f G| ≤ 1) →
      (∀ G, m < (verts G).card → f G = 0) →
      ∀ G : Graph, rankLE r G → |K x f G| ≤ C := by
  let c := x^r / (2 - x^r)
  have hd := sub_pos.mpr hr
  have hc : 1 ≤ c := by
    apply (le_div_iff₀ hd).mpr
    linarith only [one_le_pow₀ hx (n := r)]
  have hcost : (2 - x^r)*c = x^r := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨c^m, pow_pos (zero_lt_one.trans_le hc) _, ?_⟩
  intro f hf hm G hG
  simpa [K, ExposureAux.row] using
    ExposureAux.estimate hx hc hcost hf hm hG (verts G) ∅ 0 (Nat.zero_le _)

end VertexSample
