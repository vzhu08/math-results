import AstraLive.YoungRuns1a.GTailLimit
import AstraLive.YoungRuns1a.GJetNormal

/-! Conjugation acts on the short list of tail jets by seven transpositions.
This certifies reality for every coordinate without a choice of root away
from the expansion point. -/
noncomputable section
namespace YoungRuns1a.GJet
open YoungRuns
open scoped ComplexConjugate

def reflect (z : GExact) : GExact := ⟨z.a,-z.b⟩
def conjTerm (q : Term) := q.map (Cubic.map reflect)

theorem val_reflect (z : GExact) : (reflect z).val = conj z.val := by
  simp [GExact.val,GExact.k,reflect]

theorem conjugate_list : (tailTerms.map conjTerm).Perm tailTerms := by
  rw [tail_normal]
  have he : tailShort.map conjTerm =
      [tail1,tail0,tail3,tail2,tail5,tail4,tail7,tail6,tail9,tail8,
       tail11,tail10,tail13,tail12,tail14] := by decide +kernel
  rw [he,tailShort]
  iterate 7
    refine (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact List.Perm.refl _

def expJet (p : GJet) : ℕ → GJet
  | 0 => 1
  | n+1 => expJet p n * p

def coordJet (i j : ℕ) (p : Term) : GJet := p.c * (expJet p.x i * expJet p.y j)

def sumJet (i j : ℕ) (ps : List Term) : GJet :=
  ps.foldr (fun p s => coordJet i j p + s) 0

theorem Germ.expJet {p : GJet} {f : ℂ → ℂ} (h : Germ p f) (n : ℕ) :
    Germ (GJet.expJet p n) (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [GJet.expJet,pow_zero]; exact Germ.one
  | succ n ih => simp only [GJet.expJet,pow_succ]; exact ih.mul h

theorem sum_tracks {a : ℝ} {ps : List Term} {us : List Mode}
    (h : List.Forall₂ (Describes a) ps us) (i j : ℕ) :
    Germ (sumJet i j ps) (fun z => seq us z i j) := by
  induction h with
  | nil => exact Germ.zero
  | cons h _ ih => exact (h.c.mul ((h.x.expJet i).mul (h.y.expJet j))).add ih

theorem eval_reflect (p : GJet) :
    evalJet (p.map reflect) = (evalJet p).map conj := by
  simp only [evalJet,Cubic.map,val_reflect]

theorem conjugate_mul (p q : Cubic ℂ) :
    (p*q).map conj = p.map conj * q.map conj := by
  change Cubic.mk (conj (p.a*q.a)) (conj (p.a*q.b+p.b*q.a))
    (conj (p.a*q.c+p.b*q.b+p.c*q.a))
    (conj (p.a*q.d+p.b*q.c+p.c*q.b+p.d*q.a)) = _
  simp only [map_add,map_mul]
  rfl

theorem expJet_reflect (p : GJet) (n : ℕ) :
    evalJet (expJet (p.map reflect) n) = (evalJet (expJet p n)).map conj := by
  induction n with
  | zero =>
    change evalJet (Cubic.scalar 1) = (evalJet (Cubic.scalar 1)).map conj
    simp [evalJet,Cubic.map,Cubic.scalar]
  | succ n ih =>
    rw [expJet,expJet,eval_mul,eval_mul,ih,eval_reflect,conjugate_mul]

def coordVal (i j : ℕ) (p : Term) := (coordJet i j p).d.val

theorem coord_reflect (i j : ℕ) (p : Term) :
    conj (coordVal i j p) = coordVal i j (conjTerm p) := by
  change ((evalJet (coordJet i j p)).map conj).d = (evalJet (coordJet i j (conjTerm p))).d
  simp only [coordJet,conjTerm,WaveTerm.map,eval_mul,eval_reflect,expJet_reflect,conjugate_mul]

theorem sum_val (i j : ℕ) (ps : List Term) :
    (sumJet i j ps).d.val = (ps.map (coordVal i j)).sum := by
  induction ps with
  | nil => exact GExact.val_zero
  | cons p ps ih =>
    change ((coordJet i j p).d + (sumJet i j ps).d).val = _
    rw [GExact.val_add,ih,List.map_cons,List.sum_cons]
    rfl

theorem sum_real (i j : ℕ) :
    conj (sumJet i j tailTerms).d.val = (sumJet i j tailTerms).d.val := by
  rw [sum_val,map_list_sum]
  refine Eq.trans ?_ (conjugate_list.map (coordVal i j)).sum_eq
  simp only [List.map_map,Function.comp_def,coord_reflect]

end YoungRuns1a.GJet
