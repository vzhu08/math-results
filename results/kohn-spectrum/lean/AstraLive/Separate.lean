import AstraLive.Products
import AstraLive.Interpolate

noncomputable section
namespace Kohn

private def shifted (f : ℕ → ℕ → ℂ) (n x y : ℕ) : ℂ :=
  ∑ a ∈ n.divisors, f (a*x) (n/a*y)

private lemma shifted_prime (f : ℕ → ℕ → ℂ) {n p : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hlt : n < p) (x y : ℕ) :
    shifted f (n*p) x y = shifted f n (p*x) y + shifted f n x (p*y) := by
  simpa only [shifted, Finset.sum_add_distrib, Nat.mul_assoc] using
    split_prime (fun a b => f (a*x) (b*y)) hn hp (Nat.not_dvd_of_pos_of_lt hn hlt)

private lemma shifted_symm (f : ℕ → ℕ → ℂ) (hs : ∀ a b, f a b = f b a) (n x y : ℕ) :
    shifted f n x y = shifted f n y x := by
  unfold shifted
  rw [swap_sum (fun a b => f (a*x) (b*y)) n]
  exact Finset.sum_congr rfl fun a _ => hs _ _

private lemma shifted_first (f : ℕ → ℕ → ℂ) (hs : ∀ a b, f a b = f b a)
    (hz : ∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, f a (n/a)) = 0)
    {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hlt : n < p) :
    shifted f n p 1 = 0 := by
  have ht : shifted f (n*p) 1 1 = 0 := by
    simpa only [shifted, Nat.mul_one] using hz (n*p) (Nat.mul_pos hn hp.pos)
  rw [shifted_prime f hn hp hlt, Nat.mul_one, shifted_symm f hs n 1 p] at ht
  exact add_self_eq_zero.mp ht

private lemma residue_pow {z : ℂ} {k a b : ℕ} (hz : z ^ k = 1) (h : Nat.ModEq k a b) :
    z ^ a = z ^ b := by
  have hr (t : ℕ) : z ^ (t % k) = z ^ t := by
    calc
      _ = z ^ (t % k + k * (t / k)) := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  rw [← hr a, ← hr b, show a % k = b % k from h]

variable {ι : Type} [Fintype ι] {k : ℕ}

private def value (A B C : ι → ℂ) (R S : ι → ℕ) (a b : ℕ) : ℂ :=
  ∑ i, C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b

private def coeff (A B C : ι → ℂ) (R S : ι → ℕ) (n u v : ℕ) (i : ι) : ℂ :=
  ∑ a ∈ n.divisors, C i * (a : ℂ) ^ R i * ((n/a : ℕ) : ℂ) ^ S i *
    A i ^ (a*u) * B i ^ (n/a*v)

private lemma shifted_eval (A B C : ι → ℂ) (R S : ι → ℕ)
    (ha : ∀ l, A l ^ k = 1) (hb : ∀ l, B l ^ k = 1)
    (n : ℕ) {x y u v : ℕ} (hx : Nat.ModEq k x u) (hy : Nat.ModEq k y v) :
    shifted (value A B C R S) n x y =
      ∑ i, coeff A B C R S n u v i * (x : ℂ) ^ R i * (y : ℂ) ^ S i := by
  unfold shifted value coeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [residue_pow (ha i) (hx.mul_left a), residue_pow (hb i) (hy.mul_left (n/a)),
    Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow]
  ring

private lemma interp_two {n u v : ℕ} (hk : 0 < k)
    (hu : u.Coprime k) (hv : v.Coprime k) (D : ι → ℂ) (R S : ι → ℕ)
    (h : ∀ p : ℕ, p.Prime → n < p → Nat.ModEq k p u →
      ∀ q : ℕ, q.Prime → n*p < q → Nat.ModEq k q v →
        (∑ i, D i * (p : ℂ) ^ R i * (q : ℂ) ^ S i) = 0)
    (r s : ℕ) :
    (∑ i, if R i = r ∧ S i = s then D i else 0) = 0 := by
  have aux (p : ℕ) (hp : p.Prime) (hlt : n < p) (hpu : Nat.ModEq k p u) :
      (∑ i, (if S i = s then D i else 0) * (p : ℂ) ^ R i) = 0 := by
    simpa only [ite_mul, zero_mul] using
      prime_interp hk hv (fun i => D i * (p : ℂ) ^ R i) S (h p hp hlt hpu) s
  simpa only [ite_and] using
    prime_interp hk hu (fun i => if S i = s then D i else 0) R aux r

theorem separate (hk : 0 < k) (A B C : ι → ℂ) (R S : ι → ℕ)
    (ha : ∀ l, A l ^ k = 1) (hb : ∀ l, B l ^ k = 1) :
    let f := fun a b : ℕ => ∑ i, C i * (a : ℂ) ^ R i * (b : ℂ) ^ S i * A i ^ a * B i ^ b
    (∀ a b : ℕ, f a b = f b a) →
    (∀ n : ℕ, 0 < n → (∑ a ∈ n.divisors, f a (n/a)) = 0) →
    ∀ (r s n u v : ℕ), 0 < n → u.Coprime k → v.Coprime k →
    (∑ a ∈ n.divisors, ∑ i, (if R i = r ∧ S i = s then C i else 0) *
      (a : ℂ)^r * ((n/a : ℕ) : ℂ)^s * A i ^ (a*u) * B i ^ (n/a*v)) = 0 := by
  intro f hs hz r s n u v hn hu hv
  have hsingle (x w : ℕ) (hw : w.Coprime k) (hx : Nat.ModEq k x w) :
      shifted f n x 1 = 0 := by
    have hp (p : ℕ) (hpp : p.Prime) (hlt : n < p) (hpw : Nat.ModEq k p w) :
        (∑ i, coeff A B C R S n w 1 i * (p : ℂ) ^ R i) = 0 := by
      have ht := shifted_first f hs hz hn hpp hlt
      rw [show f = value A B C R S from rfl, shifted_eval A B C R S ha hb n hpw
        (Nat.ModEq.refl 1)] at ht
      simpa only [Nat.cast_one, one_pow, mul_one] using ht
    rw [show f = value A B C R S from rfl, shifted_eval A B C R S ha hb n hx (Nat.ModEq.refl 1)]
    simpa only [Nat.cast_one, one_pow, mul_one] using
      prime_eval hk hw (coeff A B C R S n w 1) R hp (x : ℂ)
  have hcross (p : ℕ) (hp : p.Prime) (hlt : n < p) (hpu : Nat.ModEq k p u)
      (q : ℕ) (hq : q.Prime) (hgt : n*p < q) (hqv : Nat.ModEq k q v) :
      (∑ i, coeff A B C R S n u v i * (p : ℂ) ^ R i * (q : ℂ) ^ S i) = 0 := by
    have ht := shifted_first f hs hz (Nat.mul_pos hn hp.pos) hq hgt
    rw [shifted_prime f hn hp hlt, Nat.mul_one,
      hsingle (p*q) (u*v) (hu.mul_left hv) (hpu.mul hqv), zero_add,
      shifted_symm f hs n q p] at ht
    rw [← shifted_eval A B C R S ha hb n hpu hqv]
    exact ht
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (interp_two hk hu hv _ R S hcross r s)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : R i = r ∧ S i = s
  · simp only [h, and_self, ↓reduceIte, coeff]
  · simp [h]

end Kohn
