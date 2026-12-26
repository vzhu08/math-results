import AstraLive.StrangCells

/-! Construct each exact stage as W + t U(t) with U continuous at zero. -/
noncomputable section
open Filter Topology
namespace StrangDG

def charge (u : State) (i a : Bool) :=
  (∑ j : Bool, ∫ y in (0 : ℝ)..1, u i j (node a) y) - 1

def field (M : Field) (u : State) (i a : Bool) :=
  ∑ l : Bool, ∑ c : Bool, M i a l c * charge u l c

theorem charge_eq {u} (hu : Tensor u) (i a) :
    charge u i a = (∑ j : Bool, u i j (node a) (1/2)) - 1 := by
  unfold charge
  congr 1
  exact Finset.sum_congr rfl fun j _ => ((hu i j).2 _).integral

theorem neutral (i a) : charge W i a = 0 := by
  rw [charge_eq start]
  simp [W]
  ring

theorem field_cont (M : Field) {U} (h : Family U) (i a) :
    ContinuousAt (fun t => field M (path U t) i a) 0 := by
  have e (t l c) := charge_eq (h.path t) l c
  simp only [field, e, Fintype.sum_bool]
  have := h.path_cont
  fun_prop

def speed (j : Bool) (y : ℝ) := (if j then y else y - 1) / 2

def driftStep (U : ℝ → State) (t : ℝ) : State := fun i j x y =>
  U t i j x y + lerp (fun b =>
    change t (speed j (node b)) (fun z => path U t (!i) j z (node b))
      (fun z => path U t i j z (node b)) x) y

def kickStep (M : Field) (U : ℝ → State) (t : ℝ) : State := fun i j x y =>
  U t i j x y + lerp (fun a =>
    change t (field M (path U t) i a) (path U t i (!j) (node a))
      (path U t i j (node a)) y) x

private theorem lerp_cont {f : ℝ → Bool → ℝ} (h : ∀ b, ContinuousAt (fun t => f t b) 0)
    (x : ℝ) : ContinuousAt (fun t => lerp (f t) x) 0 := by
  unfold lerp
  fun_prop

theorem Family.drift {U} (h : Family U) : Family (driftStep U) := by
  constructor
  · intro t i j
    exact ⟨fun y => ((h.tensor t i j).1 y).add (lerp_along
      (f := fun b => change t (speed j (node b))
        (fun z => StrangDG.path U t (!i) j z (node b))
        (fun z => StrangDG.path U t i j z (node b))) (fun _ => change_line ..) y),
      fun x => ((h.tensor t i j).2 x).add (lerp_line _)⟩
  · intro i j x y
    unfold driftStep
    apply (h.cont i j x y).add
    apply lerp_cont
    intro b
    exact change_cont (v := fun _ => speed j (node b))
      (p := fun t z => StrangDG.path U t (!i) j z (node b))
      (f := fun t z => StrangDG.path U t i j z (node b)) continuousAt_const
      (fun z => h.path_cont ..) (fun z => h.path_cont ..)

theorem Family.kick {U} (h : Family U) (M) : Family (kickStep M U) := by
  constructor
  · intro t i j
    exact ⟨fun y => ((h.tensor t i j).1 y).add (lerp_line _),
      fun x => ((h.tensor t i j).2 x).add (lerp_along
        (f := fun a => change t (field M (StrangDG.path U t) i a)
          (StrangDG.path U t i (!j) (node a)) (StrangDG.path U t i j (node a)))
        (fun _ => change_line ..) x)⟩
  · intro i j x y
    unfold kickStep
    apply (h.cont i j x y).add
    apply lerp_cont
    intro a
    exact change_cont (v := fun t => field M (StrangDG.path U t) i a)
      (p := fun t => StrangDG.path U t i (!j) (node a))
      (f := fun t => StrangDG.path U t i j (node a)) (field_cont M h i a)
      (fun z => h.path_cont ..) (fun z => h.path_cont ..)

def Drift (t : ℝ) (u w : State) : Prop := ∀ j b : Bool,
  let y := node b
  let v := if j then y else y - 1
  Remap (t * v / 2) (fun i x => u i j x y) (fun i x => w i j x y)

def Kick (M : Field) (t : ℝ) (u w : State) : Prop := ∀ i a : Bool,
  Remap (t * field M u i a) (fun j y => u i j (node a) y) (fun j y => w i j (node a) y)

private theorem shifts {v : ℝ → ℝ} (hv : ContinuousAt v 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), |t * v t| < 1 :=
  (continuousAt_id.mul hv).abs.eventually (gt_mem_nhds (by simp))

theorem drift_exact {U} (h : Family U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Drift t (path U t) (path (driftStep U) t) := by
  have bound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j b, |t * speed j (node b)| < 1 :=
    eventually_all.mpr fun j => eventually_all.mpr fun b =>
      shifts (v := fun _ => speed j (node b)) continuousAt_const
  filter_upwards [bound] with t ht hpos j b
  dsimp only
  rw [mul_div_assoc]
  refine remap_change hpos (ht j b) (fun i => (h.path t i j).1 _) ?_
  intro i x
  simp only [path, driftStep, at_node]
  rw [mul_add, ← add_assoc]
  rfl

theorem kick_exact (M) {U} (h : Family U) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → Kick M t (path U t) (path (kickStep M U) t) := by
  have bound : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i a, |t * field M (path U t) i a| < 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => shifts (field_cont M h i a)
  filter_upwards [bound] with t ht hpos i a
  refine remap_change hpos (ht i a) (fun j => (h.path t i j).2 _) ?_
  intro j y
  simp only [path, kickStep, at_node]
  rw [mul_add, ← add_assoc]
  rfl

def zeroPath : ℝ → State := fun _ _ _ _ _ => 0

theorem zero_family : Family zeroPath := by
  have h : Line (fun _ => 0) := ⟨0,0,fun _ => by simp⟩
  exact ⟨fun _ _ _ => ⟨fun _ => h, fun _ => h⟩, fun _ _ _ _ => continuousAt_const⟩

theorem path_zero (U) : path U 0 = W := by ext; simp [path]
theorem start_eq (t) : path zeroPath t = W := by ext; simp [path, zeroPath]

def full (M) := driftStep (kickStep M (driftStep zeroPath))

theorem full_family (M) : Family (full M) := (zero_family.drift.kick M).drift

-- Only the velocity average of the leading coefficient enters the tangent.
-- For a bilinear state that average is the midpoint value.
def direction (i j : Bool) (x : ℝ) : ℝ :=
  if j then response 0 (fun z => W (!i) j z 0) (fun z => W i j z 0) x
  else response 0 (fun z => W (!i) j (1-z) 0) (fun z => W i j (1-z) 0) (1-x)

private theorem node_change (i j b) (x : ℝ) :
    change 0 (speed j (node b)) (fun z => W (!i) j z (node b))
      (fun z => W i j z (node b)) x =
    (if j then node b else 1-node b) / 2 * direction i j x := by
  have hn : 0 < node b ∧ node b < 1 := by
    cases b <;> constructor <;> linarith [nodes.1,nodes.2.1,nodes.2.2]
  cases j
  · have hv : speed false (node b) ≤ 0 := by simp [speed]; linarith [hn.2]
    simp only [change,max_eq_right hv,max_eq_left (neg_nonneg.mpr hv),zero_mul,neg_zero,
      zero_add,direction,Bool.false_eq_true,ite_false]
    rw [show -speed false (node b) = (1-node b)/2 by simp [speed]; ring]
    rfl
  · have hv : 0 ≤ speed true (node b) := by simp [speed]; linarith [hn.1]
    simp only [change,max_eq_left hv,max_eq_right (neg_nonpos.mpr hv),zero_mul,
      add_zero,direction,ite_true]
    rfl

theorem drift_zero (U i j x) : driftStep U 0 i j x (1/2) =
    U 0 i j x (1/2) + direction i j x / 4 := by
  simp only [driftStep, path_zero, node_change]
  let f := fun y : ℝ => (if j then y else 1-y) / 2 * direction i j x
  have hf : Line f := by
    refine ⟨f 0, f 1 - f 0, fun z => ?_⟩
    cases j <;> simp [f] <;> ring
  change _ + lerp (fun b => f (node b)) (1/2) = _
  rw [lerp_exact hf]
  cases j <;> simp [f] <;> ring

theorem kick_zero (M U i j x y) : kickStep M U 0 i j x y = U 0 i j x y := by
  simp [kickStep,path_zero,field,neutral,change,lerp]

theorem midpoint (M i j x) : full M 0 i j x (1/2) = direction i j x / 2 := by
  rw [full, drift_zero, kick_zero, drift_zero]
  unfold zeroPath
  ring

end StrangDG
