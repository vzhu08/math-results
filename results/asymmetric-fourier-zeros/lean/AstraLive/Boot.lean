import AstraLive.Common
import AstraLive.Series
open FourierTransform Filter Set
open scoped FourierTransform Topology
noncomputable section
namespace AsymmetricFourier

namespace Boot

variable {L Ω X : Set ℝ} {τ : ℝ}

def BoundedAt (a : X → ℂ) (p : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ x : X, rad x ^ p * ‖a x‖ ≤ B

lemma initial (g : Test) (p : ℕ) (X : Set ℝ) :
    ∃ B, BoundedAt (fun x : X => g x) p B := by
  let B : ℝ := 2 ^ p * ((Finset.Iic (p,(0 : ℕ))).sup
    fun m => SchwartzMap.seminorm ℂ m.1 m.2) g
  refine ⟨B, ?_, ?_⟩
  · unfold B
    exact mul_nonneg (by positivity) (apply_nonneg _ _)
  · intro x
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (p,0))
      (k := p) (n := 0) le_rfl le_rfl g x.val
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, rad] using h

def decay (x : ℝ) := (rad x ^ 4)⁻¹

lemma decay_nonneg (x : ℝ) : 0 ≤ decay x := inv_nonneg.mpr (pow_nonneg (rad_pos _).le _)

lemma restrict_aux {α β : Type} (d : α → ℝ) (hd : ∀ x, 0 ≤ d x)
    (hs : Summable d) (e : β → α) (hi : Function.Injective e) :
    Summable (fun x => d (e x)) ∧ (∑' x, d (e x)) ≤ ∑' x, d x := by
  have hx := hs.comp_injective hi
  exact ⟨hx, Summable.tsum_le_tsum_of_inj e hi (fun x _ => hd x)
    (fun _ => le_rfl) hx hs⟩

lemma restrict_decay (hs : Summable (fun x : L => decay x)) (hX : X ⊆ L) :
    Summable (fun x : X => decay x) ∧ (∑' x : X, decay x) ≤ ∑' x : L, decay x :=
  restrict_aux (fun x : L => decay x) (fun x => decay_nonneg x) hs
    (inclusion hX) (inclusion_injective hX)

def defect (P : Packets L Ω τ) (x j : ℝ) : ℂ :=
  (if x = j then 1 else 0) - P.f j x

def step (P : Packets L Ω τ) (a : X → ℂ) (x : X) : ℂ :=
  ∑' j : X, a j * defect P x j

lemma start (ht : τ < 1) : ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → 6 + τ * (p + 1) ≤ p := by
  obtain ⟨p₀,hp⟩ := exists_nat_ge ((6 + τ) / (1 - τ))
  refine ⟨p₀, ?_⟩
  intro p h
  have he := (div_le_iff₀ (sub_pos.mpr ht)).mp
    (le_trans hp (Nat.cast_le.mpr h : (p₀:ℝ) ≤ p))
  linarith


lemma power {p : ℕ} (hp : 6 + τ * (p + 1) ≤ p) (a : ℝ) :
    rad a ^ 2 * (rad a ^ τ)^(p+1) * rad a ^ 4 ≤ rad a ^ p := by
  have h := rad_pos a
  have hle : ((2:ℕ):ℝ) + τ * ((p+1 : ℕ):ℝ) + ((4:ℕ):ℝ) ≤ (p:ℝ) := by
    push_cast
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le (rad_one a) hle
  rwa [Real.rpow_add h, Real.rpow_add h, Real.rpow_mul_natCast h.le,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast] at hpow

lemma weighted {a : X → ℂ} {p : ℕ} {B C t : ℝ} (j : X)
    (ha : BoundedAt a p B) (hC : 0 ≤ C)
    (ht : t * rad j ^ 4 ≤ C * rad j ^ p) :
    ‖a j‖ * t ≤ C * B * decay j := by
  unfold decay
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (rad_pos _) _), mul_assoc]
  calc
    _ ≤ ‖a j‖ * (C * rad j ^ p) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = C * (rad j ^ p * ‖a j‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ha.2 j) hC

lemma point_bound (P : Packets L Ω τ) {p : ℕ} (hp : 6 + τ * (p + 1) ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Set ℝ}, X ⊆ L → ∀ {a : X → ℂ} {B : ℝ},
      BoundedAt a p B → ∀ x j : X,
        rad x ^ (p+1) * ‖a j * defect P x j‖ ≤ C * B * decay j := by
  obtain ⟨C,hC,hpck⟩ := P.defect (p+1)
  refine ⟨C,hC,?_⟩
  intro X hX a B ha x j
  rw [norm_mul, mul_left_comm]
  apply weighted j ha hC.le
  calc
    _ ≤ (C * rad j ^ 2 * (rad j ^ τ)^(p+1)) * rad j ^ 4 :=
      mul_le_mul_of_nonneg_right (hpck j (hX j.property) x (hX x.property))
        (pow_nonneg (rad_pos _).le _)
    _ = C * (rad j ^ 2 * (rad j ^ τ)^(p+1) * rad j ^ 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power hp j) hC.le


/-- One extra power of the radius, uniformly for every restriction of L. -/
lemma gain (hs : Summable (fun x : L => decay x)) (P : Packets L Ω τ)
    {p : ℕ} (hp : 6 + τ * (p + 1) ≤ p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {X : Set ℝ}, X ⊆ L → ∀ {a : X → ℂ} {B : ℝ},
      BoundedAt a p B → BoundedAt (step P a) (p + 1) (D * B) := by
  obtain ⟨C,hC,hpoint⟩ := point_bound P hp
  let S := ∑' x : L, decay x
  have hS : 0 ≤ S := tsum_nonneg fun x => decay_nonneg x
  refine ⟨C*S, mul_nonneg hC.le hS, ?_⟩
  intro X hX a B ha
  have hCB := mul_nonneg hC.le ha.1
  refine ⟨mul_nonneg (mul_nonneg hC.le hS) ha.1, ?_⟩
  intro x
  obtain ⟨hsm,hsub⟩ := restrict_decay hs hX
  have hsum := hsm.mul_left (C*B)
  have hn : Summable (fun j : X => ‖a j * defect P x j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (rad_one x)))
        (hpoint hX ha x j)) hsum
  unfold step
  apply le_trans (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hn)
    (pow_nonneg (rad_pos _).le _))
  rw [← tsum_mul_left]
  apply le_trans ((hn.mul_left _).tsum_le_tsum (hpoint hX ha x) hsum)
  rw [tsum_mul_left, show C * S * B = C * B * S by ring]
  exact mul_le_mul_of_nonneg_left hsub hCB


def data (P : Packets L Ω τ) (g : Test) (X : Set ℝ) : ℕ → X → ℂ
  | 0 => fun x => g x
  | n+1 => step P (data P g X n)

def Bounds (P : Packets L Ω τ) (g : Test) (X : Set ℝ) (p : ℕ) : Prop :=
  ∃ B : ℕ → ℝ, Summable B ∧ ∀ n, BoundedAt (data P g X n) p (B n)

lemma contract (hs : Summable (fun x : L => decay x)) (P : Packets L Ω τ)
    {p : ℕ} (hp : 6 + τ * (p + 1) ≤ p) :
    ∃ R : ℝ, ∀ {X : Set ℝ}, X ⊆ L → (∀ x : X, R ≤ rad x) → ∀ g : Test, Bounds P g X p := by
  obtain ⟨D,_,hgain⟩ := gain hs P hp
  refine ⟨2*D, ?_⟩
  intro X hX hR g
  obtain ⟨B,hB⟩ := initial g p X
  have hgeo := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  refine ⟨fun n => B * ((1:ℝ)/2)^n, hgeo.mul_left _, ?_⟩
  intro n
  induction n with
  | zero => simpa [data] using hB
  | succ n ih =>
    obtain ⟨_,hstep⟩ := hgain hX ih
    dsimp only at ih ⊢
    rw [pow_succ, ← mul_assoc, data]
    refine ⟨mul_nonneg ih.1 (by norm_num), ?_⟩
    intro x
    apply le_of_mul_le_mul_right _ (rad_pos x)
    rw [mul_right_comm _ _ (rad x), ← pow_succ]
    apply le_trans (hstep x)
    rw [mul_comm D, mul_assoc (B * (1/2:ℝ)^n) (1/2) (rad x)]
    have hsmall : D ≤ 1/2 * rad x := by linarith [hR x]
    exact mul_le_mul_of_nonneg_left hsmall ih.1


lemma next (hs : Summable (fun x : L => decay x)) (P : Packets L Ω τ)
    {p : ℕ} (hp : 6 + τ * (p + 1) ≤ p) (hX : X ⊆ L)
    (g : Test) (hb : Bounds P g X p) : Bounds P g X (p + 1) := by
  obtain ⟨D,_,hgain⟩ := gain hs P hp
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨M,hM⟩ := initial g (p+1) X
  let A : ℕ → ℝ := fun n => Nat.casesOn n M (fun k => D * B k)
  refine ⟨A,(summable_nat_add_iff 1).mp (hB.mul_left D), ?_⟩
  intro n
  cases n with
  | zero => exact hM
  | succ n => exact hgain hX (hb n)

/-- Only the first seminorm needs a contraction. Each further estimate
uses the preceding summable bound, with a fresh constant for the initial term. -/
lemma bootstrap (hs : Summable (fun x : L => decay x)) (P : Packets L Ω τ)
    (ht : τ < 1) :
    ∃ R : ℝ, ∀ {X : Set ℝ}, X ⊆ L → (∀ x : X, R ≤ rad x) →
      ∀ g : Test, ∀ p : ℕ, Bounds P g X p := by
  obtain ⟨p₀,hp₀⟩ := start ht
  obtain ⟨R,hR⟩ := contract hs P (hp₀ p₀ le_rfl)
  refine ⟨R,?_⟩
  intro X hX hrad g
  have base := hR hX hrad g
  intro p
  rcases le_total p p₀ with hle|hge
  · obtain ⟨B,hB,hb⟩ := base
    refine ⟨B,hB,fun n => ⟨(hb n).1, ?_⟩⟩
    intro x
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (rad_one _) hle)
      (norm_nonneg _)) ((hb n).2 x)
  · exact Nat.le_induction (motive := fun k _ => Bounds P g X k) base
      (fun k hk b => next hs P (hp₀ k hk) hX g b) p hge


def packet (P : Packets L Ω τ) (g : Test) (X : Set ℝ) (u : ℕ × X) : Test :=
  data P g X u.1 u.2 • P.f u.2

lemma seminorms (hs : Summable (fun x : L => decay x)) (P : Packets L Ω τ)
    (hX : X ⊆ L) (g : Test) (hb : ∀ n, Bounds P g X n) (p k : ℕ) :
    Summable (fun u => SchwartzMap.seminorm ℂ p k (packet P g X u)) := by
  obtain ⟨C,hC,q,hq⟩ := P.growth p k
  obtain ⟨B,hB,hbq⟩ := hb (q+4)
  have hCB : 0 ≤ fun n => C * B n := fun n => mul_nonneg hC.le (hbq n).1
  have hsum := (hB.mul_left C).mul_of_nonneg (restrict_decay hs hX).1
    hCB (fun x => decay_nonneg x)
  refine Summable.of_nonneg_of_le (fun _ => apply_nonneg _ _) ?_ hsum
  rintro ⟨n,j⟩
  change SchwartzMap.seminorm ℂ p k (data P g X n j • P.f j) ≤ C * B n * decay j
  rw [map_smul_eq_mul]
  apply weighted j (hbq n) hC.le
  rw [pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hq j (hX j.property)) (pow_nonneg (rad_pos _).le _)


lemma fiber (P : Packets L Ω τ) (a : X → ℂ) (x : X)
    (ha : Summable (fun j : X => a j * P.f j x)) :
    HasSum (fun j : X => a j * P.f j x) (a x - step P a x) := by
  classical
  have hdelta := hasSum_ite_eq' x (a x)
  have hd : HasSum (fun j : X => a j * defect P x j)
      (a x - ∑' j : X, a j * P.f j x) := by
    apply (hdelta.sub ha.hasSum).congr_fun
    intro j
    unfold defect
    rw [mul_sub]
    by_cases h : x = j
    · subst j; simp
    · have hn : x.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [h, hn]
  unfold step
  rw [hd.tsum_eq, sub_sub_cancel]
  exact ha.hasSum

lemma recover (P : Packets L Ω τ) (g : Test) (hb : Bounds P g X 0)
    (x : X) {z : ℂ} (hz : HasSum (fun u => packet P g X u x) z) : z = g x := by
  obtain ⟨B,hB,hb⟩ := hb
  have ha : Summable (fun n => data P g X n x) :=
    Summable.of_norm_bounded hB (fun n => by simpa using (hb n).2 x)
  have hsum : HasSum (fun n => data P g X n x - data P g X (n+1) x) z :=
    hz.prod_fiberwise (fun n => fiber P (data P g X n) x (hz.summable.prod_factor n))
  have ht := hsum.tendsto_sum_nat
  simp_rw [Finset.sum_range_sub' (fun n => data P g X n x)] at ht
  have hl := (tendsto_const_nhds (x := data P g X 0 x)).sub ha.tendsto_atTop_zero
  rw [sub_zero] at hl
  exact tendsto_nhds_unique ht hl
end Boot

theorem interpolate {L Ω : Set ℝ} (hc : L.Countable)
    (hs : Summable (fun x : L => ((rad x : ℝ)^4)⁻¹))
    {τ : ℝ} (ht : 0 < τ ∧ τ < 1) (P : Packets L Ω τ) :
    ∃ R : ℝ, ∀ g : Test, ∃ f : Test, (∀ x ∈ L, R ≤ rad x → f x = g x) ∧
      (∀ y ∈ Ω, 𝓕 f y = 0) := by
  obtain ⟨R,hR⟩ := Boot.bootstrap hs P ht.2
  let X := {x | x ∈ L ∧ R ≤ rad x}
  have hX : X ⊆ L := fun _ h => h.1
  have : Countable X := (hc.mono hX).to_subtype
  refine ⟨R,?_⟩
  intro g
  have hb := hR hX (fun x => x.property.2) g
  obtain ⟨f,hf,hzero⟩ := Series (ℕ × X) (Boot.packet P g X) (Boot.seminorms hs P hX g hb)
  refine ⟨f, ?_, ?_⟩
  · intro x hx hr
    exact Boot.recover P g (hb 0) ⟨x,hx,hr⟩ (hf x)
  · intro y hy
    apply (hzero y).unique
    apply hasSum_zero.congr_fun
    rintro ⟨n,j⟩
    unfold Boot.packet
    rw [fourier_smul, smul_apply, P.zero j (hX j.property) y hy, smul_zero]
end AsymmetricFourier
