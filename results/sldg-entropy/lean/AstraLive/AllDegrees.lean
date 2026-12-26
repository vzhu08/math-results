import AstraLive.Kernel

open Polynomial intervalIntegral Set Filter Topology
open MeasureTheory (volume)
noncomputable section
namespace SLDGEntropy

variable {p : ℕ} (B : Fin (p+1) → ℝ[X])

/-- The kth moment of the incoming correction, divided by the shift and
extended continuously to zero.  d is the jump and s is the slope change. -/
def corr (d s t : ℝ) (k : ℕ) := ((d-s*t)/(k+1:ℝ) + s*t/(k+2:ℝ)) * t^k

lemma corr_integral (d s t : ℝ) (k : ℕ) :
    (∫ x in (0:ℝ)..t, x^k * (d+s*(x-t))) = t * corr d s t k := by
  have h (x : ℝ) : x^k * (d+s*(x-t)) = (d-s*t)*x^k + s*x^(k+1) := by ring
  simp_rw [h]
  rw [integral_add, integral_const_mul, integral_const_mul, integral_pow, integral_pow]
  · rw [zero_pow (by omega : k+1 ≠ 0), zero_pow (by omega : k+1+1 ≠ 0)]
    simp only [corr, Nat.cast_add, Nat.cast_one, sub_zero, pow_succ]
    rw [add_assoc (k:ℝ) 1 1, one_add_one_eq_two]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) ..
  · exact Continuous.intervalIntegrable (by fun_prop) ..

/-- Lift the correction moments using the inverse moment basis. -/
def adjust (d s t : ℝ) : ℝ[X] :=
  ∑ i : Fin (p+1), C (corr d s t i) * B i

/-- Add the incoming correction to the translated affine cell. -/
def projected (a b d s t : ℝ) : ℝ[X] :=
  C (a-b*t) + C b * X + C t * adjust B d s t

lemma projected_deg (hp : 1 ≤ p) (hB : ∀ i, (B i).natDegree ≤ p)
    (a b d s t : ℝ) : (projected B a b d s t).natDegree ≤ p := by
  refine (natDegree_add_le ..).trans (max_le ?_ ((natDegree_C_mul_le ..).trans ?_))
  · exact (natDegree_add_le ..).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le _)
      ((natDegree_C_mul_le ..).trans (by simpa using hp)))
  · exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le ..).trans (hB i)

lemma eval_adjust (d s t x : ℝ) :
    (adjust B d s t).eval x =
      ∑ i : Fin (p+1), corr d s t i * (B i).eval x := by
  simp [adjust, eval_finsetSum]

lemma eval_projected (a b d s t x : ℝ) :
    (projected B a b d s t).eval x = a+b*(x-t) + t * (adjust B d s t).eval x := by
  simp only [projected, eval_add, eval_mul, eval_C, eval_X]
  ring

lemma moment_adjust
    (hM : ∀ (i k : Fin (p+1)), (∫ x in (0:ℝ)..1, x^(k:ℕ) * (B i).eval x) =
      if k = i then 1 else 0)
    (d s t : ℝ) (k : ℕ) (hk : k ≤ p) :
    (∫ x in (0:ℝ)..1, x^k * (adjust B d s t).eval x) = corr d s t k := by
  let j : Fin (p+1) := ⟨k, by omega⟩
  simp_rw [eval_adjust, Finset.mul_sum, mul_left_comm _ (corr _ _ _ _) _]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, show ∀ i,
        (∫ x in (0:ℝ)..1, x^k * (B i).eval x) = if j = i then 1 else 0
        from fun i => hM i j]
    simp [j]
  · intro i _
    exact (continuous_const.mul ((continuous_id.pow k).mul (polyCont (B i)))).intervalIntegrable ..

lemma moment_projected
    (hM : ∀ (i k : Fin (p+1)), (∫ x in (0:ℝ)..1, x^(k:ℕ) * (B i).eval x) =
      if k = i then 1 else 0)
    (a b d s t : ℝ) (prev : ℝ → ℝ)
    (hj : ∀ x, prev (1+x-t) = a+b*(x-t) + (d+s*(x-t))) (k : ℕ) (hk : k ≤ p) :
    (∫ x in (0:ℝ)..1, x^k * (projected B a b d s t).eval x) =
      (∫ x in (0:ℝ)..t, x^k * prev (1+x-t)) +
        (∫ x in t..1, x^k * (a+b*(x-t))) := by
  have hc (l r : ℝ) :
      IntervalIntegrable (fun x => x^k * (a+b*(x-t))) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) ..
  have hv : IntervalIntegrable (fun x => t * (x^k * (adjust B d s t).eval x)) volume 0 1 :=
    (continuous_const.mul ((continuous_id.pow k).mul (polyCont _))).intervalIntegrable ..
  have hd : IntervalIntegrable (fun x => x^k * (d+s*(x-t))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) ..
  simp_rw [eval_projected, hj, mul_add ( _ ^ k) (a+b*(_-t)), mul_left_comm (_ ^ k) t _]
  rw [integral_add (hc 0 1) hv, integral_const_mul, moment_adjust B hM d s t k hk,
    integral_add (hc 0 t) hd, corr_integral d s t k, ← integral_add_adjacent_intervals (hc 0 t) (hc t 1)]
  ring

lemma uniform_pos {u : ℝ → ℝ → ℝ} (hu : Continuous (fun z : ℝ × ℝ => u z.1 z.2))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < u 0 x) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, 0 < u t x := by
  have hs : IsOpen {z : ℝ × ℝ | 0 < u z.1 z.2} := isOpen_lt continuous_const hu
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0:ℝ) 1 ⊆ {z | 0 < u z.1 z.2} := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = 0 at ht
    subst t
    exact hp x hx
  obtain ⟨U,V,hU,_,h0,hI,hprod⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hs hsub
  exact Filter.eventually_of_mem (hU.mem_nhds (h0 (mem_singleton 0))) fun t ht x hx =>
    hprod (show (t,x) ∈ U ×ˢ V from ⟨ht,hI hx⟩)

lemma positive_projected (a b d s : ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, 0 < a+b*x) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Icc (0:ℝ) 1, 0 < (projected B a b d s t).eval x := by
  apply uniform_pos
  · simp only [eval_projected, eval_adjust, corr]
    have hcont (i : Fin (p+1)) : Continuous (fun z : ℝ × ℝ => (B i).eval z.2) :=
      (polyCont (B i)).comp continuous_snd
    fun_prop
  · simpa [eval_projected] using h

def cost (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1, f x * Real.log (f x)

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * Real.log x + (y-x) * (1+Real.log x) ≤ y * Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hy.ne', one_mul] at hh
  linarith

lemma log_cont {f : ℝ → ℝ} (hc : Continuous f) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ContinuousOn (fun x => Real.log (f x)) (Icc (0:ℝ) 1) :=
  hc.continuousOn.log fun x hx => (hp x hx).ne'

/-- The supporting line at the input bounds the actual change, without
having to differentiate an integral depending on the shift. -/
lemma cost_tangent {f u w : ℝ → ℝ} {t : ℝ}
    (hf : Continuous f) (hu : Continuous u) (hw : Continuous w)
    (hpf : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (hpu : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x)
    (he : ∀ x, u x - f x = t * w x) :
    cost f + t * (∫ x in (0:ℝ)..1, w x * (1+Real.log (f x))) ≤ cost u := by
  have hfc : IntervalIntegrable (fun x => f x * Real.log (f x)) volume 0 1 :=
    intOn (hf.continuousOn.mul (log_cont hf hpf))
  have huc : IntervalIntegrable (fun x => u x * Real.log (u x)) volume 0 1 :=
    intOn (hu.continuousOn.mul (log_cont hu hpu))
  have hwc : IntervalIntegrable (fun x => t * (w x * (1+Real.log (f x)))) volume 0 1 :=
    intOn (continuousOn_const.mul
      (hw.continuousOn.mul (continuousOn_const.add (log_cont hf hpf))))
  unfold cost
  rw [← integral_const_mul, ← integral_add hfc hwc]
  apply integral_mono_on zero_le_one (hfc.add hwc) huc
  intro x hx
  simpa only [he x, mul_assoc] using tangent (hpf x hx) (hpu x hx)

def gain (a b d s t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (-b + (adjust B d s t).eval x) * (1+Real.log (a+b*x))

lemma affine_cont (a b : ℝ) : Continuous (fun x => a+b*x) := by fun_prop

lemma gain_le (a b d s t : ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, 0 < a+b*x)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, 0 < (projected B a b d s t).eval x) :
    cost (fun x => a+b*x) + t * gain B a b d s t ≤ cost (fun x => (projected B a b d s t).eval x) := by
  refine cost_tangent (affine_cont a b) (polyCont _) (w := fun x => -b + (adjust B d s t).eval x)
    (continuous_const.add (polyCont _)) h hu ?_
  intro x
  rw [eval_projected]
  ring

lemma gain_cont (a b d s : ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, 0 < a+b*x) :
    Continuous (gain B a b d s) := by
  let w := fun x : ℝ => 1+Real.log (a+b*x)
  have hw : ContinuousOn w (Icc 0 1) :=
    continuousOn_const.add (log_cont (affine_cont a b) h)
  have he : gain B a b d s = fun t =>
      (-b) * (∫ x in (0:ℝ)..1, w x) +
      ∑ i : Fin (p+1), corr d s t i * ∫ x in (0:ℝ)..1, (B i).eval x * w x := by
    funext t
    change (∫ x in (0:ℝ)..1, (-b + (adjust B d s t).eval x) * w x) = _
    have h1 : IntervalIntegrable (fun x => -b * w x) volume 0 1 :=
      intOn (continuousOn_const.mul hw)
    have h2 : IntervalIntegrable (fun x => (adjust B d s t).eval x * w x) volume 0 1 :=
      intOn ((polyCont _).continuousOn.mul hw)
    simp_rw [add_mul]
    rw [integral_add h1 h2, integral_const_mul]
    simp_rw [eval_adjust, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro i _
      exact intOn (continuousOn_const.mul ((polyCont _).continuousOn.mul hw))
  rw [he]
  unfold corr
  fun_prop

lemma transport_term (a b : ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, 0 < a+b*x) :
    (∫ x in (0:ℝ)..1, (-b)*(1+Real.log (a+b*x))) =
      a * Real.log a - (a+b)*Real.log (a+b) := by
  have hd (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun z => -((a+b*z)*Real.log (a+b*z))) ((-b)*(1+Real.log (a+b*x))) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hp := (h x hx).ne'
    have hf : HasDerivAt (fun z => a+b*z) b x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul b).const_add a
    convert (hf.mul (hf.log hp)).neg using 1
    field_simp
    ring
  have hi : IntervalIntegrable (fun x => (-b)*(1+Real.log (a+b*x))) volume 0 1 :=
    intOn (continuousOn_const.mul (continuousOn_const.add (log_cont (affine_cont a b) h)))
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  ring_nf

lemma eval_adjust_zero (d s x : ℝ) :
    (adjust B d s 0).eval x = d * (B 0).eval x := by
  rw [eval_adjust, Finset.sum_eq_single 0]
  · simp [corr]
  · intro i _ hi
    have hn : (i:ℕ) ≠ 0 := by simpa using hi
    simp [corr, zero_pow hn]
  · simp

lemma gain_zero (a b d s : ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, 0 < a+b*x) :
    gain B a b d s 0 =
      a * Real.log a - (a+b)*Real.log (a+b) +
      d * ∫ x in (0:ℝ)..1, (B 0).eval x * (1+Real.log (a+b*x)) := by
  have hw : ContinuousOn (fun x => 1+Real.log (a+b*x)) (Icc (0:ℝ) 1) :=
    continuousOn_const.add (log_cont (affine_cont a b) h)
  have h1 : IntervalIntegrable (fun x => -b * (1+Real.log (a+b*x))) volume 0 1 :=
    intOn (continuousOn_const.mul hw)
  have h2 : IntervalIntegrable (fun x => d * ((B 0).eval x * (1+Real.log (a+b*x)))) volume 0 1 :=
    intOn (continuousOn_const.mul ((polyCont _).continuousOn.mul hw))
  unfold gain
  simp_rw [eval_adjust_zero, add_mul, mul_assoc d]
  rw [integral_add h1 h2, transport_term a b h, integral_const_mul]
  ring

lemma basis_zero
    (hM : ∀ (i k : Fin (p+1)), (∫ x in (0:ℝ)..1, x^(k:ℕ) * (B i).eval x) =
      if k = i then 1 else 0) :
    ∀ i ≤ p, (∫ x in (0:ℝ)..1, x ^ i * (B 0).eval x) = (0:ℝ)^i := by
  intro i hi
  have h := hM 0 ⟨i, by omega⟩
  by_cases hz : i = 0
  · subst i; simpa using h
  · simpa [Fin.ext_iff, hz, zero_pow hz] using h

lemma basis_log
    (hK : ∀ i ≤ p, (∫ x in (0:ℝ)..1, x ^ i * (B 0).eval x) = (0:ℝ)^i) :
    (∫ x in (0:ℝ)..1, (B 0).eval x * (1+Real.log (1+1*x))) =
      1 + (∫ x in (0:ℝ)..1, (B 0).eval x * Real.log (1+x)) := by
  have h0 := hK 0 (Nat.zero_le p)
  simp only [pow_zero, one_mul] at h0
  have h1 : IntervalIntegrable (fun x => (B 0).eval x * Real.log (1+x)) volume 0 1 :=
    intOn ((polyCont _).continuousOn.mul
      (log_cont (continuous_const.add continuous_id) (by intro x hx; linarith [hx.1])))
  simp_rw [one_mul, mul_add, mul_one]
  rw [integral_add ((polyCont _).intervalIntegrable ..) h1, h0]

lemma positive_f : ∀ x ∈ Icc (0:ℝ) 1, 0 < 1+1*x := by
  intro x hx
  linarith [hx.1]

lemma positive_g {δ : ℝ} (hd : 0 < δ) : ∀ x ∈ Icc (0:ℝ) 1, 0 < 2+(δ-1)*x := by
  intro x hx
  nlinarith [hx.2, mul_nonneg hd.le hx.1]

/-- Only the inflow to the first cell jumps. The transport terms telescope,
leaving the endpoint evaluation term and the cost at the other trace. -/
lemma gain_pos (hp : 1 ≤ p) (hB : ∀ i, (B i).natDegree ≤ p)
    (hM : ∀ (i k : Fin (p+1)), (∫ x in (0:ℝ)..1, x^(k:ℕ) * (B i).eval x) =
      if k = i then 1 else 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      0 < gain B 1 1 δ (δ-2) 0 + gain B 2 (δ-1) 0 (2-δ) 0 := by
  let R := ∫ x in (0:ℝ)..1, (B 0).eval x * Real.log (1+x)
  have hK := basis_zero B hM
  have hr : 0 < R := endpoint_pos hp (hB 0) hK
  let δ := min R (1/2)
  have hd : 0 < δ := lt_min hr (by norm_num)
  have hdr : δ ≤ R := min_le_left ..
  refine ⟨δ, hd, min_le_right .., ?_⟩
  have hl := Real.log_lt_sub_one_of_pos (show 0 < 1+δ by linarith) (by linarith)
  have h' : (1+δ) * Real.log (1+δ) < (1+δ) * δ :=
    mul_lt_mul_of_pos_left (by linarith) (by linarith)
  rw [gain_zero B _ _ _ _ positive_f, gain_zero B _ _ _ _ (positive_g hd), basis_log B hK,
    zero_mul, add_zero, Real.log_one, one_add_one_eq_two, show 2+(δ-1) = 1+δ by ring]
  change 0 < 1 * 0 - 2 * Real.log 2 + δ * (1 + R) +
    (2 * Real.log 2 - (1+δ) * Real.log (1+δ))
  nlinarith [mul_le_mul_of_nonneg_left hdr hd.le]

lemma loss_near (δ : ℝ) (hd : 0 < δ)
    (h : 0 < gain B 1 1 δ (δ-2) 0 + gain B 2 (δ-1) 0 (2-δ) 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < ε →
      (∀ x ∈ Icc (0:ℝ) 1, 0 < (projected B 1 1 δ (δ-2) t).eval x) ∧
      (∀ x ∈ Icc (0:ℝ) 1, 0 < (projected B 2 (δ-1) 0 (2-δ) t).eval x) ∧
      -(cost fun x => (projected B 1 1 δ (δ-2) t).eval x) -
        (cost fun x => (projected B 2 (δ-1) 0 (2-δ) t).eval x) <
      -(cost fun x => 1+1*x) - (cost fun x => 2+(δ-1)*x) := by
  have hf := positive_projected B 1 1 δ (δ-2) positive_f
  have hg := positive_projected B 2 (δ-1) 0 (2-δ) (positive_g hd)
  have hc := (gain_cont B 1 1 δ (δ-2) positive_f).add
    (gain_cont B 2 (δ-1) 0 (2-δ) (positive_g hd))
  have hm := continuousAt_const.eventually_lt hc.continuousAt h
  obtain ⟨ε,he,hh⟩ := Metric.eventually_nhds_iff.mp (hf.and (hg.and hm))
  refine ⟨min ε 1, lt_min he zero_lt_one, min_le_right .., ?_⟩
  intro t ht ht'
  obtain ⟨hu,hv,htg⟩ := hh (y:=t) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact ht'.trans_le (min_le_left ..))
  refine ⟨hu,hv,?_⟩
  have hu' := gain_le B _ _ _ _ _ positive_f hu
  have hv' := gain_le B _ _ _ _ _ (positive_g hd) hv
  have hm' : 0 < t * (gain B 1 1 δ (δ-2) t + gain B 2 (δ-1) 0 (2-δ) t) := mul_pos ht htg
  linarith

theorem every_positive_degree :
  let positive := fun (u : ℝ → ℝ) => ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x
  let entropy := fun (u : ℝ → ℝ) => -(∫ x in (0 : ℝ)..1, u x * Real.log (u x))
  let moments := fun (p : ℕ) (t : ℝ) (prev curr out : ℝ → ℝ) =>
    ∀ k : ℕ, k ≤ p →
      (∫ x in (0 : ℝ)..1, x ^ k * out x) =
        (∫ x in (0 : ℝ)..t, x ^ k * prev (1 + x - t)) +
        (∫ x in t..1, x ^ k * curr (x - t))
  ∀ p : ℕ, 1 ≤ p →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      let f := fun x : ℝ => 1 + x
      let g := fun x : ℝ => 2 + (δ - 1) * x
      positive f ∧ positive g ∧
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
          ∀ t : ℝ, 0 < t → t < ε →
            ∃ a b : ℕ → ℝ,
              let u := fun x : ℝ => ∑ k ∈ Finset.range (p + 1), a k * x ^ k
              let v := fun x : ℝ => ∑ k ∈ Finset.range (p + 1), b k * x ^ k
              positive u ∧ positive v ∧
                moments p t g f u ∧ moments p t f g v ∧
                entropy u + entropy v < entropy f + entropy g := by
  intro positive entropy moments p hp
  obtain ⟨B,hB,hM⟩ := exists_basis p
  obtain ⟨δ,hd,hδ,h⟩ := gain_pos B hp hB hM
  refine ⟨δ,hd,hδ,?_⟩
  intro f g
  have hf : positive f := by simpa only [positive, f, one_mul] using positive_f
  have hg : positive g := positive_g hd
  obtain ⟨ε,he,he1,hl⟩ := loss_near B δ hd h
  refine ⟨hf,hg,ε,he,he1,?_⟩
  intro t ht hte
  let U := projected B 1 1 δ (δ-2) t
  let V := projected B 2 (δ-1) 0 (2-δ) t
  have hU : U.natDegree < p+1 := Nat.lt_succ_of_le (projected_deg B hp hB ..)
  have hV : V.natDegree < p+1 := Nat.lt_succ_of_le (projected_deg B hp hB ..)
  refine ⟨U.coeff,V.coeff,?_⟩
  dsimp only
  simp_rw [← eval_eq_sum_range' hU, ← eval_eq_sum_range' hV]
  obtain ⟨hu,hv,hloss⟩ := hl t ht hte
  refine ⟨hu,hv,?_,?_,?_⟩
  · intro k hk
    have h1 := moment_projected B hM 1 1 δ (δ-2) t g (by intro x; dsimp [g]; ring) k hk
    simpa only [U, f, one_mul] using h1
  · intro k hk
    exact moment_projected B hM 2 (δ-1) 0 (2-δ) t f (by intro x; dsimp [f]; ring) k hk
  · simpa only [U,V,f,g,entropy,cost,sub_eq_add_neg,one_mul] using hloss

end SLDGEntropy
end
