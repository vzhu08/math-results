import AstraLive.YoungRuns1a.GCubicDouble

noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open Cubic Filter Topology

abbrev Mode := ℂ → WaveTerm ℂ

/-- At the center, both coordinate ratios are bounded by b. -/
structure Describes (b : ℝ) (p : Term) (u : Mode) : Prop where
  c : Germ p.c (fun z => (u z).c)
  x : Germ p.x (fun z => (u z).x)
  y : Germ p.y (fun z => (u z).y)
  hx : ‖(u 0).x‖ ≤ b
  hy : ‖(u 0).y‖ ≤ b

namespace Describes
variable {a b : ℝ} {p q : Term} {u v : Mode}

theorem swap (h : Describes a p u) : Describes a p.swap (fun z => (u z).swap) :=
  ⟨h.c,h.y,h.x,h.hy,h.hx⟩

theorem tail (h : Describes a p u) (ha : a < 1) :
    Describes a p.tail (fun z => (u z).tail) := by
  have he : 1 - (u 0).x ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have := h.hx.trans_lt ha
    rw [← he,norm_one] at this
    exact lt_irrefl _ this)
  exact ⟨h.c.mul ((Germ.one.sub h.x).inv he), h.x,h.y,h.hx,h.hy⟩

private theorem product {A B C D E F : PairJet} {f g i j k l : ℂ → ℂ → ℂ}
    (hc : Double A f) (hd : Double B g) (hx : Double C i) (hu : Double D j)
    (hy : Double E k) (hv : Double F l)
    (hx' : 1 - i 0 0 * j 0 0 ≠ 0) (hy' : 1 - k 0 0 * l 0 0 ≠ 0) :
    Double (pairSix A B C D E F)
      (fun x y => f x y*g x y*(1-i x y*j x y)⁻¹*(1-k x y*l x y)⁻¹) :=
  ((hc.mul hd).mul ((Double.one.sub (hx.mul hu)).inv hx')).mul
    ((Double.one.sub (hy.mul hv)).inv hy')

theorem pair (h : Describes a p u) (k : Describes b q v) (ha : a ≤ 1) (hb : b < 1) :
    Double (paired p q) (fun x y => (u x).pair (v y)) := by
  have hn {x y : ℂ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : 1 - x*y ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh := (norm_mul_le x y).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg y) (hx.trans ha)).trans_lt (hy.trans_lt hb))
    rw [← he,norm_one] at hh
    exact lt_irrefl _ hh
  exact product (Double.outer h.c) (Double.inner k.c)
    (Double.outer h.x) (Double.inner k.x) (Double.outer h.y) (Double.inner k.y)
    (hn h.hx k.hx) (hn h.hy k.hy)

end Describes

def pairRow (u : Mode) (vs : List Mode) (x y : ℂ) :=
  vs.foldr (fun v s => (u x).pair (v y) + s) 0

def pairSum (us vs : List Mode) (x y : ℂ) :=
  us.foldr (fun u s => pairRow u vs x y + s) 0

def Extracts (c : GExact) (f : ℂ → ℂ → ℂ) :=
  ∃ p : PairJet, Double p f ∧ p.d.d = c

theorem Extracts.add {a b : GExact} {f g : ℂ → ℂ → ℂ}
    (h : Extracts a f) (k : Extracts b g) : Extracts (a+b) (fun x y => f x y + g x y) := by
  obtain ⟨p,h,rfl⟩ := h
  obtain ⟨q,k,rfl⟩ := k
  exact ⟨p+q,h.add k,rfl⟩

theorem Extracts.zero : Extracts 0 (fun _ _ => 0) := ⟨0,Double.zero,rfl⟩

variable {a b : ℝ} {ps qs : List Term} {us vs : List Mode}

theorem extracts_row {p : Term} {u : Mode} (h : Describes a p u)
    (k : List.Forall₂ (Describes b) qs vs) (ha : a ≤ 1) (hb : b < 1) :
    Extracts (row p qs) (pairRow u vs) := by
  induction k with
  | nil => exact Extracts.zero
  | cons hk _ ih => exact (Extracts.add ⟨_,h.pair hk ha hb,rfl⟩ ih)

theorem extracts_total (h : List.Forall₂ (Describes a) ps us)
    (k : List.Forall₂ (Describes b) qs vs) (ha : a ≤ 1) (hb : b < 1) :
    Extracts (total ps qs) (pairSum us vs) := by
  induction h with
  | nil => exact Extracts.zero
  | cons hu _ ih => exact (extracts_row hu k ha hb).add ih

end YoungRuns1a.GJet
