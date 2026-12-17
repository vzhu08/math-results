import AstraLive.Window

namespace URec.Elim

open Set Finset
open scoped Classical
noncomputable section

theorem p_nat (n : ℕ) : Poly (fun _ => (n:ℝ)) := by
  simpa using Poly.const (n:ℚ)

theorem p_eps (n : ℕ) : Poly (fun _ => eps n) := by
  simpa [eps] using Poly.const (1/((n:ℚ)+1))

variable {S : Finset Index}

theorem Aff.neg {f} (h : Aff S f) : Aff S (fun w x => -f w x) := by
  simpa using (Aff.par (S := S) Poly.zero).sub h

structure Four (S : Finset Index) (f : W → X → V) : Prop where
  a : Aff S (fun w x => (f w x).1.1)
  b : Aff S (fun w x => (f w x).1.2)
  c : Aff S (fun w x => (f w x).2.1)
  d : Aff S (fun w x => (f w x).2.2)

namespace Four

theorem zero : Four S (fun _ _ => 0) :=
  ⟨.par Poly.zero,.par Poly.zero,.par Poly.zero,.par Poly.zero⟩

theorem unit : Four S (fun _ _ => pin) :=
  ⟨.par Poly.one,.par Poly.zero,.par Poly.one,.par Poly.zero⟩

theorem sample (D j : ℕ) : Four (vars D) (fun _ x => crop D x j) := by
  by_cases hj : j ≤ D
  · have h (i : Fin 4) : (j,i) ∈ vars D := by simp [vars,Nat.lt_succ_of_le hj]
    simp only [crop,if_pos hj]
    exact ⟨.var (h 0),.var (h 1),.var (h 2),.var (h 3)⟩
  simpa [crop,hj] using (zero (S := vars D))

variable {f g : W → X → V}

theorem weight (h : Four S f) (n : ℕ) :
    Four S (fun w x => scale (w n) (f w x)) := by
  have r := Poly.re n
  have i := Poly.im n
  exact ⟨(Aff.mul r h.a).sub (.mul i h.b),(Aff.mul r h.b).add (.mul i h.a),
    (Aff.mul r h.c).sub (.mul i h.d),(Aff.mul r h.d).add (.mul i h.c)⟩

theorem upper (h : Four S f) (k : Four S g) {r} (hr : Poly r) :
    Cases S (fun w x => dist (f w x) (g w x) ≤ r w) := by
  have one {a b : Row} (ha : Aff S a) (hb : Aff S b) :
      Cases S (fun w x => dist (a w x) (b w x) ≤ r w) := by
    simp only [Real.dist_eq,abs_eq_max_neg,max_le_iff]
    exact (Cases.le (ha.sub hb) (.par hr)).both (Cases.le (ha.sub hb).neg (.par hr))
  simp only [Prod.dist_eq,max_le_iff]
  exact ((one h.a k.a).both (one h.b k.b)).both ((one h.c k.c).both (one h.d k.d))

theorem lower (h : Four S f) (k : Four S g) {r} (hr : Poly r) :
    Cases S (fun w x => r w ≤ dist (f w x) (g w x)) := by
  have one {a b : Row} (ha : Aff S a) (hb : Aff S b) :
      Cases S (fun w x => r w ≤ dist (a w x) (b w x)) := by
    simp only [Real.dist_eq,abs_eq_max_neg,le_max_iff]
    exact (Cases.le (.par hr) (ha.sub hb)).either (Cases.le (.par hr) (ha.sub hb).neg)
  simp only [Prod.dist_eq,le_max_iff]
  exact ((one h.a k.a).either (one h.b k.b)).either ((one h.c k.c).either (one h.d k.d))

end Four
end
end URec.Elim
