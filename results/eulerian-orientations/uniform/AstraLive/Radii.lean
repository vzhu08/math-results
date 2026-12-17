import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Classical
open Fintype
namespace PortSpectrum

variable {V P : Type} [Fintype V] [Fintype P]

/-- Nonbacktracking transition on incoming ports. -/
def step {K : Type} [CommRing K] (v : P → V) (e : Equiv.Perm P)
    (x : P → K) (p : P) : K :=
  (∑ a : P, if v a = v p then x (e a) else 0) - x (e p)

def degree (v : P → V) (w : V) :=
  (Finset.univ.filter fun p => v p = w).card

theorem crossing (E : ℝ → (V → ℝ) → ℝ)
    (hcont : Continuous (fun z : ℝ × (V → ℝ) => E z.1 z.2))
    (hscale : ∀ t a f, E t (a • f) = a^2 * E t f)
    (a b : ℝ) (hab : a < b)
    (ha : ∃ f, f ≠ 0 ∧ E a f ≤ 0) (hb : ∀ f, f ≠ 0 → 0 < E b f) :
    ∃ t ∈ Set.Icc a b, (∀ g, 0 ≤ E t g) ∧ ∃ f, f ≠ 0 ∧ E t f = 0 := by
  have normalize (f : V → ℝ) (hf : f ≠ 0) : ‖‖f‖⁻¹ • f‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]
  let S := (Set.Icc a b ×ˢ Metric.sphere (0 : V → ℝ) 1) ∩
    {z : ℝ × (V → ℝ) | E z.1 z.2 ≤ 0}
  have compact : IsCompact S :=
    (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right
      (isClosed_le hcont continuous_const)
  have ne : S.Nonempty := by
    obtain ⟨f,hf,hle⟩ := ha
    refine ⟨(a, ‖f‖⁻¹ • f), ⟨⟨le_rfl,hab.le⟩,?_⟩,?_⟩
    · exact Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact normalize f hf)
    · change E a (‖f‖⁻¹ • f) ≤ 0
      rw [hscale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
  obtain ⟨⟨t,f⟩,⟨⟨ht,hf⟩,hle⟩,hmax⟩ := compact.exists_isMaxOn ne continuous_fst.continuousOn
  change t ∈ Set.Icc a b at ht
  change E t f ≤ 0 at hle
  change f ∈ Metric.sphere (0 : V → ℝ) 1 at hf
  have hne : f ≠ 0 := by intro he; simp [he] at hf
  have htb : t < b := lt_of_le_of_ne ht.2 (by
    rintro rfl
    exact (hb f hne).not_ge hle)
  have pos (g : V → ℝ) : 0 ≤ E t g := by
    by_contra! h
    have hg : g ≠ 0 := by
      intro he
      have hz := hscale t 0 g
      rw [zero_smul, ← he, zero_pow (by decide : 2 ≠ 0), zero_mul] at hz
      exact h.ne hz
    have cont : Continuous (fun u => E u g) := hcont.comp (continuous_id.prodMk continuous_const)
    have ev : ∀ᶠ u in nhdsWithin t (Set.Ioi t), E u g < 0 ∧ u < b :=
      (cont.continuousAt.continuousWithinAt.eventually (gt_mem_nhds h)).and
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds htb))
    obtain ⟨u,⟨hu,hb'⟩,htu⟩ := (ev.and self_mem_nhdsWithin).exists
    have hu' : t < u := htu
    apply hu'.not_ge
    have hm : (u,‖g‖⁻¹ • g) ∈ S := by
      refine ⟨⟨⟨ht.1.trans hu'.le,hb'.le⟩,?_⟩,?_⟩
      · exact Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact normalize g hg)
      · change E u (‖g‖⁻¹ • g) ≤ 0
        rw [hscale]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu.le
    exact hmax hm
  exact ⟨t, ht, pos, f, hne, le_antisymm hle (pos f)⟩

def form (v : P → V) (e : Equiv.Perm P) (t : ℝ) (f g : V → ℝ) :=
  (t^2 - 1) * (∑ i, f i * g i) +
    ∑ p, (f (v p) - t * f (v (e p))) * g (v p)

private theorem form_symm (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (t : ℝ) (f g : V → ℝ) : form v e t f g = form v e t g f := by
  have cross : (∑ p, t * f (v (e p)) * g (v p)) =
      ∑ p, t * g (v (e p)) * f (v p) := by
    refine Fintype.sum_equiv e _ _ fun p => ?_
    rw [he p]
    ring
  simp only [form, sub_mul, Finset.sum_sub_distrib, cross]
  simp_rw [mul_comm (g _)]

private theorem form_add (v : P → V) (e : Equiv.Perm P)
    (t : ℝ) (f g h : V → ℝ) (s : ℝ) :
    form v e t f (g + s • h) = form v e t f g + s * form v e t f h := by
  simp only [form,Pi.add_apply, Pi.smul_apply,smul_eq_mul,mul_add,
    mul_left_comm _ s,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem annihilate (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (t : ℝ) (f : V → ℝ) (hf : form v e t f f = 0)
    (hpos : ∀ g, 0 ≤ form v e t g g) (g : V → ℝ) :
    form v e t f g = 0 := by
  have h (s : ℝ) : 0 ≤ form v e t g g * (s*s) + (2 * form v e t f g) * s + 0 := by
    have hp := hpos (f + s • g)
    rw [form_add,form_symm v e he _ _ f,form_symm v e he _ (f + s • g) g,
      form_add,form_add,hf,form_symm v e he _ g f] at hp
    linarith only [hp]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  nlinarith

private theorem high (v : P → V) (e : Equiv.Perm P)
    (b : ℝ) (hb : card P + 1 < b) (f : V → ℝ) (hf : f ≠ 0) :
    0 < form v e b f f := by
  let S := ∑ i, f i * f i
  have hs : 0 < S := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩
  have hsq (i : V) : f i * f i ≤ S :=
    Finset.single_le_sum (f := fun j => f j * f j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have hb' : 0 < b := by linarith [Nat.cast_nonneg (α := ℝ) (card P)]
  have hlow (p : P) : -b*S ≤ (f (v p) - b * f (v (e p))) * f (v p) := by
    have he : f (v (e p)) * f (v p) ≤ S := by
      nlinarith [hsq (v p),hsq (v (e p)),sq_nonneg (f (v p) - f (v (e p)))]
    linarith only [mul_self_nonneg (f (v p)),mul_le_mul_of_nonneg_left he hb'.le]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hlow p
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
  have ht : 0 < b^2 - 1 - (card P : ℝ)*b := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (card P)]
  unfold form
  change 0 < (b^2-1)*S + _
  linarith only [hsum, mul_pos ht hs]

theorem principal (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (a : ℝ) (ha : 1 < a) (hn : 0 < card V)
    (havg : (a+1) * card V ≤ (card P : ℝ)) :
    ∃ t : ℝ, a ≤ t ∧ ∃ x : P → ℝ, x ≠ 0 ∧ ∀ p, step v e x p = t * x p := by
  let b : ℝ := card P + a + 2
  let E := fun t f => form v e t f f
  have hscale (t z : ℝ) (f : V → ℝ) : E t (z • f) = z^2 * E t f := by
    simp only [E,form,Pi.smul_apply,smul_eq_mul]
    rw [mul_add,mul_left_comm (z^2),Finset.mul_sum (a := z^2),Finset.mul_sum (a := z^2)]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intros
      ring
    · apply Finset.sum_congr rfl
      intros
      ring
  have hlo : E a (fun _ => 1) ≤ 0 := by
    simp [E,form]
    linarith only [mul_le_mul_of_nonneg_left havg (sub_nonneg.mpr ha.le)]
  have hnz : (fun _ : V => (1 : ℝ)) ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hn
    exact fun h => one_ne_zero (congrFun h i)
  have hcont : Continuous (fun z : ℝ × (V → ℝ) => E z.1 z.2) := by
    unfold E form
    fun_prop
  have hb : (card P : ℝ) + 1 < b := by unfold b; linarith
  have hab : a < b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) (card P)]
  obtain ⟨t,ht,hpos,f,hf,hzero⟩ :=
    crossing E hcont hscale a b hab ⟨_,hnz,hlo⟩ (high v e b hb)
  let x (p : P) := t * f (v p) - f (v (e p))
  have coord (i : V) :
      (∑ p, if v p = i then x (e p) else 0) = (t^2 - 1) * f i := by
    have h := annihilate v e he t f hzero hpos (fun j => if j = i then 1 else 0)
    have eq (p : P) : (f (v p) - t * f (v (e p))) * (if v p = i then 1 else 0) =
        -(if v p = i then x (e p) else 0) := by
      unfold x
      rw [he p]
      split <;> ring
    unfold form at h
    simp_rw [eq] at h
    simp [Finset.sum_neg_distrib] at h
    linarith
  refine ⟨t,ht.1,x,?_,?_⟩
  · intro heq
    have ht1 : 1 < t := ha.trans_le ht.1
    apply hf
    funext i
    have hc := coord i
    rw [heq] at hc
    simp only [Pi.zero_apply, ite_self, Finset.sum_const_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (by nlinarith)
  · intro p
    rw [step,coord]
    unfold x
    rw [he p]
    ring

omit [Fintype V] in
theorem modulus (v : P → V) (e : Equiv.Perm P)
    (q : ℝ) (_hq : 0 ≤ q) (hd : ∀ i, (degree v i : ℝ) ≤ q + 1)
    (z : ℂ) (x : P → ℂ) (hx : x ≠ 0) (h : ∀ p, step v e x p = z * x p) :
    ‖z‖ ≤ q := by
  obtain ⟨a, ha⟩ : ∃ a : P, x a ≠ 0 := by
    by_contra hzero
    apply hx
    funext i
    change x i = 0
    by_contra hi
    exact hzero ⟨i, hi⟩
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image (Finset.univ : Finset P)
    (fun b => ‖x b‖) ⟨a, Finset.mem_univ a⟩
  have hpos : 0 < ‖x p‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr ha) (hp a (Finset.mem_univ a))
  let s := Finset.univ.filter fun b : P => v b = v p
  have hps : p ∈ s := by simp [s]
  have hstep : step v e x p = ∑ b ∈ s.erase p, x (e b) := by
    unfold step
    rw [← Finset.sum_filter]
    exact sub_eq_iff_eq_add.mpr
      (Finset.sum_erase_add s (fun b => x (e b)) hps).symm
  have hcard : ((s.erase p).card : ℝ) ≤ q := by
    have hdeg : (s.card : ℝ) ≤ q + 1 := hd (v p)
    rw [← Finset.card_erase_add_one hps, Nat.cast_add, Nat.cast_one] at hdeg
    linarith only [hdeg]
  refine le_of_mul_le_mul_right ?_ hpos
  calc
    ‖z‖ * ‖x p‖ = ‖z * x p‖ := (norm_mul _ _).symm
    _ = ‖∑ b ∈ s.erase p, x (e b)‖ := by rw [← h p, hstep]
    _ ≤ ∑ b ∈ s.erase p, ‖x (e b)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ s.erase p, ‖x p‖ :=
      Finset.sum_le_sum fun b _ => hp (e b) (Finset.mem_univ _)
    _ = ((s.erase p).card : ℝ) * ‖x p‖ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ q * ‖x p‖ := mul_le_mul_of_nonneg_right hcard hpos.le

open scoped ComplexConjugate
open Complex

theorem nonreal (v : P → V) (e : Equiv.Perm P) (he : Function.Involutive e)
    (q : ℝ) (hd : ∀ i, (degree v i : ℝ) ≤ q + 1)
    (z : ℂ) (hz : z.im ≠ 0) (x : P → ℂ) (hx : x ≠ 0) (h : ∀ p, step v e x p = z * x p) :
    ‖z‖ ^ 2 ≤ q := by
  let s (i : V) := ∑ p : P, if v p = i then x (e p) else 0
  have eq (p) : s (v p) = z * x p + x (e p) := sub_eq_iff_eq_add.mp (h p)
  let C := ∑ p, x p * conj (x (e p))
  let N := ∑ p, normSq (x p)
  let A := ∑ i, normSq (s i)
  have hn : 0 < N := by
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ => normSq_nonneg _)
      ⟨p,Finset.mem_univ _,normSq_pos.mpr hp⟩
  have hc : conj C = C := by
    unfold C
    rw [map_sum]
    refine Fintype.sum_equiv e _ _ fun p => ?_
    simp [he p,mul_comm]
  have fiber {K : Type} [AddCommMonoid K] (g : P → K) :
      (∑ i : V, ∑ p ∈ Finset.univ.filter (fun p => v p = i), g p) = ∑ p, g p :=
    Finset.sum_fiberwise_of_maps_to (g := v) (fun _ _ => Finset.mem_univ _) _
  have ha : (A : ℂ) = z * C + (N : ℂ) := by
    calc
      _ = ∑ p, s (v p) * conj (x (e p)) := by
        unfold A
        rw [ofReal_sum, ← fiber]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_conj]
        have hs : s i = ∑ p ∈ Finset.univ.filter (fun p => v p = i), x (e p) := by
          exact (Finset.sum_filter ..).symm
        conv => lhs; rhs; rw [hs,map_sum]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      _ = _ := by
        simp_rw [eq,add_mul,mul_assoc z, mul_conj]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ofReal_sum,
          Equiv.sum_comp e (fun p => normSq (x p))]
  have cz : C = 0 := by
    have hIm := congrArg Complex.im ha
    simp only [ofReal_im,add_im,mul_im,conj_eq_iff_im.mp hc,mul_zero,zero_add,
      add_zero] at hIm
    rw [← conj_eq_iff_re.mp hc,(mul_eq_zero.mp hIm.symm).resolve_left hz,ofReal_zero]
  have an : A = N := ofReal_injective (by simpa [cz] using ha)
  have hu : (∑ p, normSq (s (v p))) ≤ (q + 1) * N := by
    rw [← an]
    unfold A
    rw [← fiber, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ = ∑ _p ∈ Finset.univ.filter (fun p => v p = i), normSq (s i) :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hd i) (normSq_nonneg _)
  have heq : (∑ p, normSq (s (v p))) = (normSq z + 1) * N := by
    simp_rw [eq, normSq_add, normSq_mul, mul_assoc z]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.mul_sum,
      ← Complex.re_sum, ← Finset.mul_sum, show (∑ p, x p * conj (x (e p))) = 0 from cz,
      Equiv.sum_comp e (fun p => normSq (x p))]
    simp [N,add_mul]
  rw [heq] at hu
  rw [Complex.sq_norm]
  exact le_of_add_le_add_right ((mul_le_mul_iff_left₀ hn).mp hu)

end PortSpectrum
