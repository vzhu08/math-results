import AstraLive.ProjectOrder
import AstraLive.Diagonal

noncomputable section
namespace Kohn

variable {ι : Type} [Fintype ι] {k c : ℕ}
open Polynomial

private theorem project_pair (hk : 0 < k) (A B : ι → ℂ) (P Q : ι → Polynomial ℂ)
    (ha : ∀ l, A l ^ k = 1) (hb : ∀ l, B l ^ k = 1)
    (he : ∀ l, orderOf (A l) = orderOf (B l))
    (f g : ι → ℕ → ℂ)
    (hf : ∀ l (n : ℕ), (P l).eval (n:ℂ) * A l ^ n = f l n)
    (hg : ∀ l (n : ℕ), (Q l).eval (n:ℂ) * B l ^ n = g l n)
    (h : ∀ n, (∑ l, f l n) + (∑ l, g l n) = 0) (N n : ℕ) :
    (∑ l, if orderOf (A l) = N then f l n else 0) +
      (∑ l, if orderOf (A l) = N then g l n else 0) = 0 := by
  let W := Sum.elim A B
  let V := Sum.elim P Q
  have hw (i) : W i ^ k = 1 := by rcases i with i|i; exact ha i; exact hb i
  have h0 (r : ℕ) : (∑ i, (V i).eval (r:ℂ) * W i ^ r) = 0 := by
    simpa only [Fintype.sum_sum_type,V,W,Sum.elim_inl,Sum.elim_inr,hf,hg] using h r
  have hu := project_order hk W V hw h0 N n
  simpa only [Fintype.sum_sum_type,V,W,Sum.elim_inl,Sum.elim_inr,hf,hg,← he] using hu

theorem project_layer (hk : 0 < k) (hc : 0 < c)
    (A B U : ι → ℂ) (R S : ι → ℕ)
    (he : ∀ i, A i ^ k = 1 ∧ B i ^ k = 1 ∧ orderOf (A i) = orderOf (B i)) :
    let t := fun (i : ι) (a b : ℕ) => U i * (a:ℂ)^R i * (b:ℂ)^S i * A i ^ a * B i ^ b
    let f := fun a b => ∑ i, t i a b
    (∀ p q : ℕ, f (p+c) q = f (q+c) p) →
    (∀ a b, 0 < a → a < c → f a b = 0) →
    (∀ a b, f a b = - f b a) →
    ∀ N : ℕ, let g := fun a b => ∑ i, if orderOf (A i) = N then t i a b else 0
    (∀ a b, 0 < a → a < c → g a b = 0) ∧
    (∀ a b, g a b = - g b a) ∧ Pattern g c := by
  intro t f hs hz hsk N g
  let P := fun (r b : ℕ) (i : ι) =>
    C (U i * (b:ℂ)^S i * A i ^ r * B i ^ b) * (X + C (r:ℂ))^R i
  let Q := fun (a : ℕ) (i : ι) => C (U i * (a:ℂ)^R i * A i ^ a) * X^S i
  have hp (r b : ℕ) (i : ι) (n : ℕ) :
      (P r b i).eval (n:ℂ) * A i ^ n = t i (n+r) b := by
    simp only [P,t,eval_mul,eval_pow,eval_X,eval_add,eval_C,pow_add,Nat.cast_add]
    ring
  have hq (a : ℕ) (i : ι) (n : ℕ) :
      (Q a i).eval (n:ℂ) * B i ^ n = t i a n := by
    simp only [Q,t,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have ha := fun i => (he i).1
  have hb := fun i => (he i).2.1
  have ho := fun i => (he i).2.2
  have hz' (a b : ℕ) (h1 : 0 < a) (h2 : a < c) : g a b = 0 := by
    have h0 (n : ℕ) : (∑ i, (Q a i).eval (n:ℂ) * B i ^ n) = 0 := by
      simp only [hq]
      exact hz a n h1 h2
    simpa only [hq,← ho] using project_order hk B (Q a) hb h0 N b
  have hk' (a b) : g a b = -g b a := by
    apply eq_neg_of_add_eq_zero_left
    exact project_pair hk A B (P 0 b) (Q b) ha hb ho (fun i n => t i n b)
      (fun i n => t i b n) (hp 0 b) (hq b)
      (fun n => by change f n b + f b n = 0; rw [hsk n b,neg_add_cancel]) N a
  refine ⟨hz',hk',pattern hc ?_ hz' hk'⟩
  intro p q
  have hh := project_pair hk A B (P c q) (fun i => -Q (q+c) i) ha hb ho
    (fun i n => t i (n+c) q) (fun i n => -t i (q+c) n) (hp c q)
    (fun i n => by rw [eval_neg,neg_mul,hq])
    (fun n => by
      rw [Finset.sum_neg_distrib]
      change f (n+c) q + -f (q+c) n = 0
      rw [hs n q,add_neg_cancel]) N p
  have cond (P : Prop) [Decidable P] (w : ℂ) : (if P then -w else 0) = -(if P then w else 0) := by
    split <;> simp
  simpa only [g,cond, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] using hh

end Kohn
