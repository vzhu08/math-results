import AstraLive.Defs

/-! The auxiliary maximization is over quarter disks with a prescribed total trace. -/
noncomputable section
open Finset
namespace Wiener
variable {n : ℕ} {A : ℝ} {t d u v : Vec n}

def disks (t d : Vec n) : Prop :=
  ∀ i, 0 ≤ t i ∧ 0 ≤ d i ∧ t i ^ 2 + d i ^ 2 ≤ 1

def blend (s : ℝ) (x y : Vec n) : Vec n := fun i => (1-s)*x i + s*y i

lemma sum_blend (s : ℝ) (x y : Vec n) :
    ∑ i, blend s x y i = (1-s)*(∑ i, x i) + s*(∑ i, y i) := by
  simp [blend, sum_add_distrib, mul_sum]

lemma disks.blend_ok (h : disks t d) (k : disks u v) {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1) :
    disks (blend s t u) (blend s d v) := by
  intro i
  obtain ⟨ht,hd,hx⟩ := h i
  obtain ⟨hu,hv,hy⟩ := k i
  have hs' : 0 ≤ 1-s := sub_nonneg.mpr he
  unfold blend
  refine ⟨by positivity, by positivity, ?_⟩
  have hz := mul_nonneg (mul_nonneg hs hs')
    (add_nonneg (sq_nonneg (t i-u i)) (sq_nonneg (d i-v i)))
  linarith only [hz, mul_le_mul_of_nonneg_left hx hs', mul_le_mul_of_nonneg_left hy hs]

lemma disks.bounds (h : disks t d) (i : V n) : t i ≤ 1 ∧ d i ≤ 1 := by
  have hh := (h i).2.2
  constructor <;> nlinarith [sq_nonneg (t i), sq_nonneg (d i)]

private lemma disk_compact (n : ℕ) (A : ℝ) :
    IsCompact {p : Vec n × Vec n | disks p.1 p.2 ∧ ∑ i, p.1 i = A} := by
  apply (isCompact_Icc (a := ((0, 0) : Vec n × Vec n)) (b := (1, 1))).of_isClosed_subset
  · rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [disks, Set.ofPred_forall, Set.ofPred_and]
      apply isClosed_iInter
      intro i
      apply IsClosed.inter (isClosed_le continuous_const (by fun_prop))
      exact IsClosed.inter (isClosed_le continuous_const (by fun_prop))
        (isClosed_le (by fun_prop) continuous_const)
    · exact isClosed_eq (by fun_prop) continuous_const
  · rintro p ⟨h,_⟩
    exact ⟨⟨fun i => (h i).1, fun i => (h i).2.1⟩,
      ⟨fun i => (h.bounds i).1, fun i => (h.bounds i).2⟩⟩

lemma peak_exists (hn : 0 < n) (ha : 0 < A) (hb : A < (n : ℝ)+1) :
    ∃ t d : Vec n, disks t d ∧ ∑ i, t i = A ∧ 0 < path d ∧
      ∀ u v : Vec n, disks u v → ∑ i, u i = A → path v ≤ path d := by
  let a : ℝ := A / (n + 1 : ℝ)
  have h0 : 0 < a := by unfold a; positivity
  have h1 : a < 1 := (div_lt_one (by positivity : 0 < (n : ℝ) + 1)).mpr hb
  let x : Vec n := fun _ => a
  let y : Vec n := fun _ => 1 - a
  have hxy : disks x y := by
    intro i
    dsimp [x,y]
    exact ⟨h0.le, by linarith, by nlinarith⟩
  have hx : ∑ i, x i = A := by
    simp [x, V, a]
    field_simp
  have hy : 0 < path y := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have : 0 < 1 - a := by linarith
    simp [path, y]
    positivity
  have hc : Continuous (fun p : Vec n × Vec n => path p.2) := by unfold path; fun_prop
  obtain ⟨⟨t,d⟩, ⟨h,h'⟩, hmax⟩ :=
    (disk_compact n A).exists_isMaxOn ⟨(x,y), hxy, hx⟩ hc.continuousOn
  exact ⟨t, d, h, h', hy.trans_le (hmax (a := (x,y)) ⟨hxy,hx⟩),
    fun u v huv he => hmax (a := (u,v)) ⟨huv,he⟩⟩

end Wiener
