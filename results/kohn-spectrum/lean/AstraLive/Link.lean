import AstraLive.Remove
import AstraLive.Products

namespace Kohn

variable {ι : Type} [Fintype ι]

private lemma restrict_power {p h L a : ℕ} {A : ℂ}
    (ha : A ^ (p^h*L) = 1) (hc : a.Coprime p) (i : ℕ) :
    (A^a) ^ (p^i*L) = 1 ↔ A ^ (p^i*L) = 1 := by
  rw [← pow_mul, mul_comm a, pow_mul]
  refine ⟨fun hh => ?_, fun hh => by rw [hh, one_pow]⟩
  have hr : (A ^ (p^i*L)) ^ (p^h) = 1 := by
    rw [← pow_mul, mul_assoc, mul_comm L, mul_comm (p^i), pow_mul, ha, one_pow]
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hh) (orderOf_dvd_of_pow_eq_one hr)
  rw [show a.gcd (p^h) = 1 from hc.pow_right _] at hd
  simpa using orderOf_dvd_iff_pow_eq_one.mp hd

noncomputable def test (A B C : ι → ℂ) (r s n u v : ℕ) :=
  ∑ a ∈ n.divisors, ∑ i, C i * (a : ℂ)^r * ((n/a : ℕ) : ℂ)^s *
    A i ^ (a*u) * B i ^ (n/a*v)

private theorem step {p L h D n : ℕ} (hp : p.Prime) (hc : p.Coprime L)
    (hd : D ∣ L) (hn : 0 < n) (hnp : n.Coprime p)
    (A B C : ι → ℂ) (r s : ℕ)
    (ha : ∀ i, A i ^ (p^h*L) = 1) (hb : ∀ i, B i ^ (p^h*L) = 1)
    (he : ∀ i, orderOf (A i) = orderOf (B i))
    (H : ∀ t u v : ℕ, u.Coprime (p*D) → v.Coprime (p*D) →
      test A B C r s (n*p^t) u v = 0)
    (x y : ℕ) (hx : x.Coprime D) (hy : y.Coprime D) :
    test A B C r s n x y = 0 := by
  let J := ↥n.divisors × ι
  let A' : J → ℂ := fun l => A l.2 ^ l.1.val
  let B' : J → ℂ := fun l => B l.2 ^ (n/l.1.val)
  let C' : J → ℂ := fun l => C l.2 * (l.1.val : ℂ)^r * ((n/l.1.val : ℕ) : ℂ)^s
  have hA (l : J) : A' l ^ (p^h*L) = 1 := by
    dsimp [A']
    rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]
  have hB (l : J) : B' l ^ (p^h*L) = 1 := by
    dsimp [B']
    rw [← pow_mul, mul_comm, pow_mul, hb, one_pow]
  have hE (l : J) (i : ℕ) : A' l ^ (p^i*L) = 1 ↔ B' l ^ (p^i*L) = 1 := by
    have hdv := Nat.dvd_of_mem_divisors l.1.property
    dsimp [A',B']
    rw [restrict_power (ha _) (Nat.Coprime.of_dvd_left hdv hnp),
      restrict_power (hb _) (Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hdv) hnp),
      ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, he]
  have ht (u v : ℕ) (hu : u.Coprime (p*D)) (hv : v.Coprime (p*D)) :
      Orth C' (label A' p ((p : ℂ)^r) u) (label B' p ((p : ℂ)^s) v) := by
    intro t
    have hh := H t u v hu hv
    unfold test at hh
    rw [split_power (fun a b => ∑ i, C i * (a : ℂ)^r * (b : ℂ)^s *
      A i ^ (a*u) * B i ^ (b*v)) hn hp (hp.coprime_iff_not_dvd.mp hnp.symm)] at hh
    refine Eq.trans ?_ hh
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_attach n.divisors]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [A',B',C',label]
    simp only [Nat.cast_mul,Nat.cast_pow,mul_pow,← pow_mul, Nat.mul_assoc]
    rw [Nat.mul_comm r j,Nat.mul_comm s (t-j)]
    ring
  have hne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have eq := eliminate hp hc hd (pow_ne_zero r hne) (pow_ne_zero s hne)
    h A' B' C' hA hB hE ht x y hx hy
  rw [Fintype.sum_prod_type] at eq
  unfold test
  rw [← Finset.sum_attach]
  refine Eq.trans ?_ eq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp [A',B',C']
  rw [pow_mul,pow_mul]

theorem all_units (A B C : ι → ℂ) (r s : ℕ)
    (he : ∀ i, orderOf (A i) = orderOf (B i))
    (D R : ℕ) (hd : 0 < D) (hc : D.Coprime R)
    (ha : ∀ i, A i ^ (D*R) = 1) (hb : ∀ i, B i ^ (D*R) = 1)
    (h : ∀ n u v : ℕ, 0 < n → n.Coprime R → u.Coprime D → v.Coprime D →
      test A B C r s n u v = 0) (x y : ℕ) :
    (∑ i, C i * A i ^ x * B i ^ y) = 0 := by
  induction D using Nat.strong_induction_on generalizing R with
  | ind D ih =>
    by_cases ht : D = 1
    · subst D
      simpa [test] using h 1 x y Nat.one_pos (by simp) (by simp) (by simp)
    obtain ⟨p,L,e,hp,hpl,he0,hL,hlt,hD⟩ := remove_prime (show 1 < D by omega)
    rw [hD, Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff he0] at hc
    rw [hD, mul_assoc] at ha hb
    apply ih L hlt (p^e*R) hL (hpl.symm.pow_right e |>.mul_right hc.2)
    · rw [mul_left_comm]; exact ha
    · rw [mul_left_comm]; exact hb
    intro n u v hn hnp hu hv
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff he0] at hnp
    apply step hp (hpl.mul_right hc.1) (dvd_mul_right L R) hn hnp.1 A B C r s ha hb he _ u v hu hv
    intro t a b ha' hb'
    apply h _ _ _ (Nat.mul_pos hn (pow_pos hp.pos t)) (hnp.2.mul_left (hc.1.pow_left _))
    all_goals
      rw [hD, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff he0,
        ← Nat.coprime_mul_iff_right]
      assumption

end Kohn
