import AstraLive.Gap
import AstraLive.Network
import AstraLive.Bidisk

open Polynomial Finset
namespace PortField
noncomputable section
open scoped Classical

def spin (w : ℝ) (b : Bool) : ℂ := if b then w else 1

def edge (a b c : ℝ) (i j : Bool) : ℂ :=
  if i then (if j then c else b) else (if j then b else a)

theorem estimate (a b c w g ε : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c < a) (hm : 2*b < a+c)
    (hw : 0 ≤ w) (hw' : w < 1) (hg : 0 < g) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (V S E : Type) [Fintype V] [Fintype S] [Fintype E]
      (e : E × Bool ≃ V × S) (U : Finset E)
      (F : (S → Bool) → ℂ) (D : Bool → ℂ) (r : ℂ),
      (∀ (σ : Equiv.Perm S) c, F (c ∘ σ) = F c) →
      (∀ z : ℂ, ‖z‖ < 1 → (∑ c, F c * ∏ i, if c i then z else 1) ≠ 0) →
      (∀ i j, (g:ℂ)*spin w i*spin w j + r*D i*D j = edge a b c i j) →
      (∀ j : S, localForm F (fun i => if i = j then D else spin w) = 0) →
      (∀ s : Finset E, s.Nonempty → s.card ≤ K → s ⊆ U →
        ∃ v : V, ∃ j : S, ∀ i : S, (e.symm (v,i)).1 ∈ s ↔ i = j) →
      ‖total e F (fun t i j => if t ∈ U then edge a b c i j else (g:ℂ)*spin w i*spin w j)‖ ≤
        ‖(g:ℂ)^Fintype.card E * (localForm F (fun _ => spin w))^Fintype.card V‖ *
          Real.exp (ε * Fintype.card E) := by
  obtain ⟨δ,hδ,H⟩ := PortDisk.segment _ _ _ _ _ hb hc h hm hw hw' hg
  obtain ⟨K,hK⟩ := PortTube.growth δ ε hδ hε
  refine ⟨K,?_⟩
  intro V S E _ _ _ e U F D r sym diag rep kill small
  let k := fun (j : E) => if j ∈ U then r else 0
  let p := series e F (spin w) D g k
  let B := fun (z : ℂ) (t : E) (i j : Bool) =>
    (g:ℂ)*spin w i*spin w j + z*k t * D i * D j
  have ev (z : ℂ) : p.eval z = total e F (B z) := expand _ _ _ _ _ _ _
  have gap' := gap e F (spin w) D g k K kill (by
    intro s hs hle ok
    apply small s hs hle
    intro j hj
    by_contra hj'
    exact ok j hj (by simp [k,hj']))
  have stable (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (z : ℂ)
      (hz : ‖(s:ℂ)-z‖ < δ) : p.eval z ≠ 0 := by
    rw [ev]
    apply PortDisk.network e F sym diag (B z) (1+δ) (by linarith)
    intro t u v hu hv
    by_cases ht : t ∈ U
    · have bb (i j : Bool) : B z t i j =
          (1-z)*g*spin w i*spin w j + z*edge a b c i j := by
        unfold B
        rw [← rep i j,show k t = r from ite_eq_left ht]
        ring
      intro he
      apply H s hs z u v hz hu hv
      simp only [bb,edge,spin,ite_true,Bool.false_eq_true,ite_false] at he
      linear_combination he
    · intro he
      apply H 0 (by simp) 0 u v (by simpa) hu hv
      simp only [B,show k t = 0 from ite_eq_right ht,spin,ite_true,
        Bool.false_eq_true,ite_false] at he
      linear_combination he
  have ht := hK p (IsAlgClosed.splits _) stable gap'.2
  have start : p.eval 0 =
      (g:ℂ)^Fintype.card E * (localForm F (fun _ => spin w))^Fintype.card V := by
    rw [ev]
    simpa [B] using rank_one e F (fun _ => spin w) (fun _ => g)
  have finish : B 1 = fun t i j =>
      if t ∈ U then edge a b c i j else (g:ℂ)*spin w i*spin w j := by
    funext t i j
    by_cases ht : t ∈ U
    · simp [B,k,ht,rep]
    simp [B,k,ht]
  rw [start,ev,finish] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr gap'.1) hε.le)) (norm_nonneg _))

end
end PortField
