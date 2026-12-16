import AstraLive.HPhysicalErrors
import AstraLive.OddWallExtension

/-! Bilinear lattice evaluation of a finite list of geometric modes.
Each product is summed using square summability on the full lattice. -/
noncomputable section
namespace YoungRuns.HJet
open Filter Topology
open scoped ComplexConjugate InnerProductSpace

def bar (u : Lattice) : Lattice :=
  ⟨fun x => conj (u.val x), u.property.norm.mono fun _ => (Complex.norm_conj _).le⟩

def dot (u : Lattice) := innerSL ℂ (bar u)

theorem dot_sum (u v : Lattice) :
    HasSum (fun x : LatticePoint => u.val x * v.val x) (dot u v) := by
  refine (lp.hasSum_inner (𝕜 := ℂ) (bar u) v).congr_fun ?_
  intro x
  rw [RCLike.inner_apply']
  change _ = conj (conj (u.val x)) * v.val x
  rw [starRingEnd_self_apply]

theorem dot_sym (u v : Lattice) : dot u v = dot v u := by
  rw [← (dot_sum u v).tsum_eq, ← (dot_sum v u).tsum_eq]
  exact tsum_congr fun x => mul_comm _ _

def cell (p : ℕ × ℕ) : LatticePoint := (p.1,p.2)

theorem cell_injective : Function.Injective cell := by
  intro p q h
  simpa [cell, Prod.ext_iff] using h

theorem cell_of_inside {x : LatticePoint} (hx : Quadrant x) : x ∈ Set.range cell :=
  ⟨(x.1.toNat,x.2.toNat),by simp [cell,Int.toNat_of_nonneg hx.1,Int.toNat_of_nonneg hx.2]⟩

theorem dot_cells (u v : Lattice) (ho : ∀ p, ¬Quadrant p → u.val p = 0) :
    HasSum (fun x => u.val (cell x) * v.val (cell x)) (dot u v) := by
  refine (cell_injective.hasSum_iff (f := fun x => u.val x * v.val x) ?_).mpr (dot_sum _ _)
  intro x hx
  rw [ho x (fun h => hx (cell_of_inside h)), zero_mul]

theorem dot_geo {x y a b : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    dot (geometricQ x y) (geometricQ a b) = (1-x*a)⁻¹ * (1-y*b)⁻¹ := by
  have hp {s t : ℂ} (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) : ‖s*t‖ < 1 :=
    (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hs.le).trans_lt ht)
  refine ((hasSum_geometric_of_norm_lt_one (hp hx ha)).mul_eq
    (hasSum_geometric_of_norm_lt_one (hp hy hb)) ?_).symm
  refine (dot_cells _ _ fun _ => geometricQ_outside hx hy).congr_fun ?_
  rintro ⟨i,j⟩
  simp only [cell, geometricQ_entry hx hy, geometricQ_entry ha hb, mul_pow]
  ring

def sample (p : WaveTerm ℂ) : FieldQ := fun i j => p.c * (p.x^i * p.y^j)

def seq (us : List Mode) (z : ℂ) : FieldQ :=
  us.foldr (fun u s => sample (u z) + s) 0

def column (d : ℂ) (p : WaveTerm ℂ) := p.c • geometricQ (d*p.x) (d*p.y)

def synth (d : ℂ) (us : List Mode) (z : ℂ) :=
  us.foldr (fun u s => column d (u z) + s) 0

def Fits (d : ℂ) (p : WaveTerm ℂ) : Prop := ‖d*p.x‖ < 1 ∧ ‖d*p.y‖ < 1

def Fit (d : ℂ) (us : List Mode) (z : ℂ) : Prop := ∀ u ∈ us, Fits d (u z)

theorem fit_near {d : ℂ} {a : ℝ} {us : List Mode} {ps : List Term}
    (h : List.Forall₂ (Describes a) ps us) (ha : ‖d‖ * a < 1) :
    ∀ᶠ z in 𝓝 0, Fit d us z := by
  induction h with
  | nil => simp [Fit]
  | cons h _ ih =>
    have small {q : HJet} {f : ℂ → ℂ} (hf : Germ q f) (hb : ‖f 0‖ ≤ a) :
        ∀ᶠ z in 𝓝 0, ‖d*f z‖ < 1 := by
      have hc : ContinuousAt (fun z => ‖d*f z‖) 0 :=
        (continuousAt_const.mul (Cubic.Tracks.cont hf)).norm
      apply hc.eventually (gt_mem_nhds _)
      change ‖d*f 0‖ < 1
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg d)).trans_lt ha
    filter_upwards [ih,small h.x h.hx,small h.y h.hy] with z hz hx hy u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨hx,hy⟩
    · exact hz _ hu

theorem synth_lift {d z : ℂ} {us : List Mode} (h : Fit d us z) :
    LiftQ d (synth d us z) (seq us z) := by
  induction us with
  | nil => exact ⟨by simp [synth],by simp [synth,seq]⟩
  | cons u us ih =>
    obtain ⟨hx,hy⟩ := h u List.mem_cons_self
    refine LiftQ.add (u := column d (u z)) (f := sample (u z)) ?_
      (ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu)))
    constructor
    · intro x ho
      simp [column,geometricQ_outside hx hy ho]
    · intro i j
      simp only [column,sample,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
        geometricQ_entry hx hy,mul_pow,pow_add]
      ring

variable {d e x y : ℂ} {u v : Mode} {us vs : List Mode}

theorem dot_column {p q : WaveTerm ℂ} (h : Fits d p) (k : Fits e q) (he : d*e = 1) :
    dot (column d p) (column e q) = p.pair q := by
  have eq (a b : ℂ) : d*a*(e*b) = a*b := by rw [mul_mul_mul_comm,he,one_mul]
  rw [column, column, map_smul, dot_sym, map_smul, dot_sym,
    dot_geo h.1 h.2 k.1 k.2, eq, eq, smul_eq_mul,smul_eq_mul]
  unfold WaveTerm.pair
  ring

theorem dot_row (h : Fits d (u x)) (k : Fit e vs y) (he : d*e = 1) :
    dot (column d (u x)) (synth e vs y) = pairRow u vs x y := by
  induction vs with
  | nil => exact map_zero _
  | cons v vs ih =>
    change dot _ (column e (v y) + synth e vs y) = (u x).pair (v y) + pairRow u vs x y
    rw [map_add,dot_column h (k v List.mem_cons_self) he,
      ih (fun _ hv => k _ (List.mem_cons_of_mem _ hv))]

theorem dot_synth (h : Fit d us x) (k : Fit e vs y) (he : d*e = 1) :
    dot (synth d us x) (synth e vs y) = pairSum us vs x y := by
  induction us with
  | nil => rw [dot_sym]; exact map_zero _
  | cons u us ih =>
    change dot (column d (u x) + synth d us x) _ = pairRow u vs x y + pairSum us vs x y
    rw [dot_sym,map_add,dot_sym _ (column _ _),dot_sym _ (synth d us x),
      dot_row (h u List.mem_cons_self) k he, ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))]

end YoungRuns.HJet
