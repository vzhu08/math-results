import AstraLive.Filter
import AstraLive.Collapse

namespace Kohn

variable {ι : Type} [Fintype ι]

theorem eliminate {p L D : ℕ} (hp : p.Prime) (hc : p.Coprime L)
    (hd : D ∣ L) {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (e : ℕ) (A B C : ι → ℂ)
    (ha : ∀ l, A l ^ (p^e*L) = 1) (hb : ∀ l, B l ^ (p^e*L) = 1)
    (he : ∀ l i, A l ^ (p^i*L) = 1 ↔ B l ^ (p^i*L) = 1)
    (h : ∀ u v : ℕ, u.Coprime (p * D) → v.Coprime (p * D) →
      Orth C (label A p w u) (label B p z v))
    (x y : ℕ) (hx : x.Coprime D) (hy : y.Coprime D) :
    (∑ l, C l * A l ^ x * B l ^ y) = 0 := by
  induction e generalizing A B C with
  | zero =>
    simp only [pow_zero, one_mul] at ha hb
    have rep (a : ℕ) (h : a.Coprime D) : ∃ u, u.Coprime (p * D) ∧ Nat.ModEq L u a := by
      by_cases hdv : p ∣ a
      · have hm : Nat.ModEq D (a + L) a := Nat.add_modEq_left_iff.mpr hd
        refine ⟨a+L, Nat.Coprime.mul_right ?_ (hm.gcd_eq.trans h), Nat.add_modEq_right⟩
        exact (hp.coprime_iff_not_dvd.mpr fun h' =>
          hp.coprime_iff_not_dvd.mp hc ((Nat.dvd_add_right hdv).mp h')).symm
      · exact ⟨a, (hp.coprime_iff_not_dvd.mpr hdv).symm.mul_right h, Nat.ModEq.refl a⟩
    obtain ⟨u,hu,hux⟩ := rep x hx
    obtain ⟨v,hv,hvy⟩ := rep y hy
    have hh := h u v hu hv 0
    simp only [Nat.zero_add,Finset.sum_range_one,label,pow_zero,one_mul,Nat.sub_zero] at hh
    refine Eq.trans ?_ hh
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_eq_pow_of_modEq hux (ha l),pow_eq_pow_of_modEq hvy (hb l)]
  | succ e ih =>
    rw [pow_succ, mul_right_comm] at ha hb
    let P := fun l => A l ^ (p^e*L) = 1
    classical
    let A' := fun l => if P l then A l else 1
    let B' := fun l => if P l then B l else 1
    let C' := fun l => if P l then C l else 0
    have eq (a b : ℕ) (hu : a.Coprime D) (hv : b.Coprime D) :
        (∑ l, C l * A l ^ a * B l ^ b) = ∑ l, C' l * A' l ^ a * B' l ^ b := by
      rw [collapse _ A B hp.pos ha hb (fun l => he l e)
        (mixed hp hc hd ha hb hw hz h hu hv)]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : P l <;> simp [A',B',C',P] at hl ⊢ <;> simp [hl]
    rw [eq x y hx hy]
    apply ih A' B' C'
    · intro l
      by_cases hl : P l
      · simpa only [A',ite_eq_left hl] using (show A l ^ (p^e*L) = 1 from hl)
      · simp [A',hl]
    · intro l
      by_cases hl : P l
      · simpa only [B',ite_eq_left hl] using (he l e).mp hl
      · simp [B',hl]
    · intro l i
      by_cases hl : P l <;> simp [A',B',hl,he l i]
    · intro u v hu hv n
      have hpD := Nat.Coprime.of_dvd_right hd hc
      have h1 := Nat.Coprime.of_dvd_right (dvd_mul_left D p) hu
      have h2 := Nat.Coprime.of_dvd_right (dvd_mul_left D p) hv
      refine Eq.trans ?_ (h u v hu hv n)
      refine Finset.sum_congr rfl fun i _ => ?_
      have hq := congrArg (fun c => w^i * z^(n-i) * c)
        (eq _ _ ((hpD.pow_left i).mul_left h1) ((hpD.pow_left (n-i)).mul_left h2))
      simp only [Finset.mul_sum] at hq
      unfold label
      refine Eq.trans ?_ (hq.symm.trans ?_)
      all_goals exact Finset.sum_congr rfl fun l _ => by ac_rfl

end Kohn
