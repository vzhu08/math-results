import AstraLive.Convolve
import AstraLive.Lift
import Mathlib.GroupTheory.OrderOfElement

namespace Kohn

variable {ι : Type} [Fintype ι]
noncomputable def label (A : ι → ℂ) (p : ℕ) (w : ℂ) (u : ℕ) (l : ι) (i : ℕ) :=
  w ^ i * A l ^ (p ^ i * u)

omit [Fintype ι] in
private theorem cutoff {p M a b u v x y : ℕ} {A : ι → ℂ}
    (ha : ∀ l, A l ^ (M*p) = 1) (hw : ℂ) (hab : b ≤ a)
    (hu : Nat.ModEq (M*p) (p^a*u) x) (hv : Nat.ModEq (M*p) (p^b*v) y)
    (hxy : Nat.ModEq M x y) :
    let F := diffSeq (a-b) (hw^(a-b)) (label A p hw u) (label A p hw v)
    (∀ l i, a < i → F l i = 0) ∧ (∀ l, F l a = hw^a * (A l ^ x - A l ^ y)) := by
  intro F
  have eq (l : ι) (r : ℕ) :
      F l (a+r) = hw ^ (a+r) * ((A l ^ x) ^ (p^r) - (A l ^ y) ^ (p^r)) := by
    have he : a+r-(a-b) = b+r := by omega
    have hu' : A l ^ (p ^ (a+r) * u) = (A l ^ x) ^ (p^r) := by
      rw [pow_add, mul_right_comm, pow_mul, pow_eq_pow_of_modEq hu (ha l)]
    have hv' : A l ^ (p ^ (b+r) * v) = (A l ^ y) ^ (p^r) := by
      rw [pow_add, mul_right_comm, pow_mul, pow_eq_pow_of_modEq hv (ha l)]
    change diffSeq _ _ _ _ l _ = _
    rw [diffSeq, ite_eq_left (show a-b ≤ a+r by omega), he, label, label, hu', hv',
      ← mul_assoc, ← pow_add, show a-b+(b+r) = a+r by omega, mul_sub]
  constructor
  · intro l i hi
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [Nat.add_assoc, eq]
    have ht : Nat.ModEq (M*p) (x*p^(r+1)) (y*p^(r+1)) := by
      rw [pow_succ, ← mul_assoc, ← mul_assoc]
      exact (hxy.mul_right _).mul_right' p
    rw [← pow_mul, ← pow_mul, pow_eq_pow_of_modEq ht (ha l), sub_self, mul_zero]
  · intro l
    simpa using eq l 0

private theorem filter_row {p L D e : ℕ} (hp : p.Prime) (hc : p.Coprime L)
    (hd : D ∣ L) {A : ι → ℂ} (ha : ∀ l, A l ^ (p^e*L*p) = 1)
    {w : ℂ} (hw : w ≠ 0) {x y : ℕ} (hx : x.Coprime D) (hy : y.Coprime D)
    (he : Nat.ModEq (p^e*L) x y) :
    ∃ (F : ι → ℕ → ℂ) (a : ℕ) (c : ℂ), c ≠ 0 ∧
      (∀ l i, a < i → F l i = 0) ∧ (∀ l, F l a = c * (A l ^ x - A l ^ y)) ∧
      ∀ C G, (∀ u : ℕ, u.Coprime (p * D) → Orth C (label A p w u) G) → Orth C F G := by
  obtain ⟨a,u,hu,hxu⟩ := lift_unit hp hc hd (e+1) x hx
  obtain ⟨b,v,hv,hyv⟩ := lift_unit hp hc hd (e+1) y hy
  rw [pow_succ, mul_right_comm] at hxu hyv
  rcases le_total b a with h|h
  · obtain ⟨h1,h2⟩ := cutoff ha w h hxu hyv he
    exact ⟨_,a,w^a,pow_ne_zero _ hw,h1,h2, fun C G H => (H u hu).sub (H v hv) _ _⟩
  · obtain ⟨h1,h2⟩ := cutoff ha w h hyv hxu he.symm
    refine ⟨_,b,-(w^b),neg_ne_zero.mpr (pow_ne_zero _ hw),h1,?_,
      fun C G H => (H v hv).sub (H u hu) _ _⟩
    intro l
    rw [h2,neg_mul, ← mul_neg,neg_sub]

theorem mixed {p L D e : ℕ} (hp : p.Prime) (hc : p.Coprime L)
    (hd : D ∣ L) {A B C : ι → ℂ}
    (ha : ∀ l, A l ^ (p^e*L*p) = 1) (hb : ∀ l, B l ^ (p^e*L*p) = 1)
    {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0)
    (h : ∀ u v : ℕ, u.Coprime (p * D) → v.Coprime (p * D) →
      Orth C (label A p w u) (label B p z v))
    {x y : ℕ} (hx : x.Coprime D) (hy : y.Coprime D) (i j : ℕ) :
    (∑ l, C l * A l ^ x * B l ^ y *
      (1 - (A l ^ (p^e*L)) ^ i) * (1 - (B l ^ (p^e*L)) ^ j)) = 0 := by
  let M := p^e*L
  have hstep (a r : ℕ) (h : a.Coprime D) :
      (a+M*r).Coprime D ∧ Nat.ModEq M a (a+M*r) :=
    ⟨(Nat.add_modEq_left_iff.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd (p^e)) r)).gcd_eq.trans h,
      (Nat.add_modEq_left_iff.mpr (dvd_mul_right M r)).symm⟩
  obtain ⟨F,a,c,hc',hf,he,hf'⟩ := filter_row hp hc hd ha hw hx (hstep x i hx).1 (hstep x i hx).2
  obtain ⟨G,b,d,hd',hg,hh,hg'⟩ := filter_row hp hc hd hb hz hy (hstep y j hy).1 (hstep y j hy).2
  have ho : Orth C F G :=
    (hg' C F fun v hv => (hf' C _ fun u hu => h u v hu hv).symm).symm
  apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero hc' hd')
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (ho.top hf hg)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [he, hh, pow_add, pow_add, pow_mul (A l) M i, pow_mul (B l) M j]
  dsimp [M]
  ring

end Kohn
