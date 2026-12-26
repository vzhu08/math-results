import AstraLive.StrangLine

/-! Tensor reconstruction and positivity near the neutral state. -/
noncomputable section
open Filter Topology
namespace StrangDG

abbrev State := Bool → Bool → ℝ → ℝ → ℝ
abbrev Field := Bool → Bool → Bool → Bool → ℝ

def node (b : Bool) : ℝ := (1 + (if b then 1 else -1) / Real.sqrt 3) / 2
def shape (i : Bool) (x : ℝ) := if i then 2 - 63 / 64 * x else 1 + x
def W : State := fun i j x _ =>
  if j then shape i x / 3 else (3 - shape i x) / 3

def Cell (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ y, Line (fun x => u x y)) ∧ ∀ x, Line (u x)

def Tensor (u : State) : Prop := ∀ i j, Cell (u i j)
def Positive (u : State) : Prop := ∀ i j, ∀ x ∈ Set.Icc (0 : ℝ) 1,
  ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < u i j x y
def Valid (u : State) : Prop := ∀ i j : Bool,
  (∃ a b c d : ℝ, ∀ x y : ℝ, u i j x y = a + b*x + c*y + d*x*y) ∧
  ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 < u i j x y

theorem Cell.coeffs {u} (h : Cell u) :
    ∃ a b c d : ℝ, ∀ x y : ℝ, u x y = a + b*x + c*y + d*x*y := by
  obtain ⟨a,b,h₀⟩ := h.1 0
  obtain ⟨c,d,h₁⟩ := h.1 1
  refine ⟨a,b,c-a,d-b,fun x y => ?_⟩
  dsimp only at h₀ h₁
  rw [(h.2 x).interp y, h₀, h₁]
  ring

theorem valid {u} (h : Tensor u) (hp : Positive u) : Valid u :=
  fun i j => ⟨(h i j).coeffs, hp i j⟩

theorem start : Tensor W := by
  intro i j
  constructor
  · intro y
    refine ⟨W i j 0 y, W i j 1 y - W i j 0 y, fun x => ?_⟩
    cases i <;> cases j <;> simp [W, shape] <;> ring
  · intro x
    exact ⟨W i j x 0, 0, fun y => by simp [W]⟩

theorem posW : Positive W := by
  intro i j x hx y _
  cases i <;> cases j <;> simp [W, shape] <;> linarith [hx.1,hx.2]

theorem nodes : 0 < node false ∧ node false < node true ∧ node true < 1 := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h1 : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hp : 0 < Real.sqrt 3 := by linarith
  have ha : 1 / Real.sqrt 3 < 1 := (div_lt_one hp).mpr h1
  have hb := one_div_pos.mpr hp
  simp only [node, Bool.false_eq_true, ite_false, ite_true, neg_div]
  exact ⟨by linarith, by linarith, by linarith⟩

def lerp (f : Bool → ℝ) (z : ℝ) : ℝ :=
  f false + ((z - node false) / (node true - node false)) * (f true - f false)

theorem at_node (f : Bool → ℝ) (b : Bool) : lerp f (node b) = f b := by
  have ne := sub_ne_zero.mpr nodes.2.1.ne'
  cases b <;> simp [lerp,ne]

theorem lerp_line (f : Bool → ℝ) : Line (lerp f) := by
  refine ⟨lerp f 0, lerp f 1 - lerp f 0, fun x => ?_⟩
  unfold lerp
  ring

theorem lerp_along {f : Bool → ℝ → ℝ} (h : ∀ b, Line (f b)) (y : ℝ) :
    Line (fun x => lerp (fun b => f b x) y) := by
  obtain ⟨a,b,e⟩ := h false
  obtain ⟨c,d,r⟩ := h true
  refine ⟨lerp (fun i => if i then c else a) y,
    lerp (fun i => if i then d else b) y, fun x => ?_⟩
  simp [lerp,e,r]
  ring

theorem lerp_exact {f : ℝ → ℝ} (h : Line f) (x : ℝ) :
    lerp (fun b => f (node b)) x = f x := by
  obtain ⟨a,b,e⟩ := h
  have ne := sub_ne_zero.mpr nodes.2.1.ne'
  simp only [lerp,e]
  field_simp
  ring

def path (U : ℝ → State) (t : ℝ) : State :=
  fun i j x y => W i j x y + t * U t i j x y

structure Family (U : ℝ → State) : Prop where
  tensor : ∀ t, Tensor (U t)
  cont : ∀ i j x y, ContinuousAt (fun t => U t i j x y) 0

theorem Family.path {U} (hu : Family U) (t) : Tensor (path U t) :=
  fun i j => ⟨fun y => ((start i j).1 y).add (((hu.tensor t i j).1 y).scale t),
    fun x => ((start i j).2 x).add (((hu.tensor t i j).2 x).scale t)⟩

theorem Family.path_cont {U} (hu : Family U) (i j x y) :
    ContinuousAt (fun t => StrangDG.path U t i j x y) 0 :=
  continuousAt_const.add (continuousAt_id.mul (hu.cont i j x y))

private theorem line_pos {f} (h : Line f) (h₀ : 0 < f 0) (h₁ : 0 < f 1)
    (x) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < f x := by
  rw [h.interp x]
  by_cases hz : x = 0
  · simpa [hz] using h₀
  nlinarith [mul_pos (lt_of_le_of_ne hx.1 (Ne.symm hz)) h₁,
    mul_nonneg (sub_nonneg.mpr hx.2) h₀.le]

theorem Family.positive {U} (hu : Family U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Positive (StrangDG.path U t) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have p (x y) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < StrangDG.path U t i j x y :=
    (hu.path_cont i j x y).eventually (lt_mem_nhds (by simpa [StrangDG.path] using posW i j x hx y hy))
  have h₀ := Set.left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have h₁ := Set.right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  filter_upwards [p 0 0 h₀ h₀, p 0 1 h₀ h₁, p 1 0 h₁ h₀, p 1 1 h₁ h₁]
    with t h00 h01 h10 h11 x hx y hy
  have H := hu.path t i j
  exact line_pos (H.1 y) (line_pos (H.2 0) h00 h01 y hy)
    (line_pos (H.2 1) h10 h11 y hy) x hx

end StrangDG
