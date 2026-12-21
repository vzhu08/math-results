import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Incidence pairings for regular pseudographs. -/

noncomputable section
open scoped Classical
open Fintype
namespace CircuitPorts

structure Pairing (A : Type) where
  mate : A → A
  inv : Function.Involutive mate
  free : ∀ x, mate x ≠ x

variable {A V : Type} {r : ℕ}

instance [Finite A] : Finite (Pairing A) :=
  Finite.of_injective Pairing.mate (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl)

instance [Finite A] : Fintype (Pairing A) := Fintype.ofFinite _

abbrev Slot (r : ℕ) := Fin (2 * r)
abbrev Port (V : Type) (r : ℕ) := V × Slot r
abbrev State (V : Type) (r : ℕ) := V → Pairing (Slot r)

/-- Local mates never change vertex. -/
def localPairs (m : State V r) : Pairing (Port V r) where
  mate x := (x.1, (m x.1).mate x.2)
  inv x := Prod.ext rfl ((m x.1).inv x.2)
  free x h := (m x.1).free x.2 (congrArg Prod.snd h)

/-- Ports in the same alternating component form one unoriented circuit. -/
def Circuit (e p : Pairing A) := Quot (fun x y => e.mate x = y ∨ p.mate x = y)

def Flips (e : Pairing A) (c : A → Bool) : Prop :=
  ∀ x, c (e.mate x) = !(c x)

def Balanced (c : Slot r → Bool) : Prop :=
  card {i // c i = true} = r

def Eulerian (e : Pairing (Port V r)) (c : Port V r → Bool) : Prop :=
  Flips e c ∧ ∀ v, Balanced (fun i => c (v, i))




section Alternation
open Equiv.Perm

/-- Comparing the two directed orbits gives a reference orientation. -/
private theorem reference [Finite A] (e p : Pairing A) :
    ∃ c, Flips e c ∧ Flips p c := by
  let E : Equiv.Perm A := ⟨e.mate,e.mate,e.inv,e.inv⟩
  let P : Equiv.Perm A := ⟨p.mate,p.mate,p.inv,p.inv⟩
  let f := E * P
  have sep (x : A) (n : ℕ) : (f ^ n) x ≠ E x := by
    induction n using Nat.strong_induction_on generalizing x with
    | ind n ih =>
      match n with
      | 0 => rw [pow_zero, Equiv.Perm.one_apply]; exact (e.free x).symm
      | 1 =>
        rw [pow_one]
        exact fun h => p.free x (E.injective h)
      | n+2 =>
        intro h
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply] at h
        have eq := f.injective (show f ((f ^ n) (f x)) = f (E (f x)) from
          h.trans (congrArg E (show x = P (E (f x)) by
            change x = p.mate (e.mate (e.mate (p.mate x)))
            rw [e.inv,p.inv])))
        exact ih n (by omega) (f x) eq
  let O := Quotient (SameCycle.setoid f)
  let q : A → O := Quotient.mk _
  let : Finite O := Finite.of_surjective q Quotient.mk_surjective
  let : Fintype O := Fintype.ofFinite _
  let rank := Fintype.equivFin O
  have distinct (x : A) : rank (q x) ≠ rank (q (E x)) := by
    intro h
    have same : f.SameCycle x (E x) := Quotient.exact (rank.injective h)
    obtain ⟨n,hn⟩ := same.exists_nat_pow_eq
    exact sep x n hn
  have eq (x : A) : q (P x) = q (E x) := by
    apply Quotient.sound
    have h : f.SameCycle (P x) (f (P x)) := SameCycle.rfl.apply_right
    have he : f (P x) = E x := congrArg E (p.inv x)
    rwa [he] at h
  have flip (x : A) : decide (rank (q (E x)) < rank (q x)) =
      !(decide (rank (q x) < rank (q (E x)))) := by
    rcases lt_or_gt_of_ne (distinct x) with h | h <;> simp [h,h.not_gt]
  refine ⟨fun x => decide (rank (q x) < rank (q (E x))), ?_, ?_⟩
  · intro x
    change decide (rank (q (E x)) < rank (q (E (E x)))) = _
    rw [show E (E x) = x from e.inv x]
    exact flip x
  · intro x
    change decide (rank (q (P x)) < rank (q (E (P x)))) = _
    have hq : q (E (P x)) = q x := Quotient.sound (SameCycle.rfl.apply_left (f := f))
    rw [eq,hq]
    exact flip x

/-- Two compatible orientations differ by one bit per unoriented component. -/
private theorem compatible [Fintype A] (e p : Pairing A) :
    card {c // Flips e c ∧ Flips p c} = 2 ^ Nat.card (Circuit e p) := by
  let : Finite (Circuit e p) := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  obtain ⟨c,he,hp⟩ := reference e p
  let toggle := fun (d : Circuit e p → Bool) (x : A) => c x ^^ d (Quot.mk _ x)
  have valid (d : Circuit e p → Bool) : Flips e (toggle d) ∧ Flips p (toggle d) := by
    constructor
    · intro x
      have h : (Quot.mk _ x : Circuit e p) = Quot.mk _ (e.mate x) := Quot.sound (Or.inl rfl)
      simp [toggle,he x,h]
    · intro x
      have h : (Quot.mk _ x : Circuit e p) = Quot.mk _ (p.mate x) := Quot.sound (Or.inr rfl)
      simp [toggle,hp x,h]
  let diff := fun d : {c // Flips e c ∧ Flips p c} =>
    (Quot.lift (fun x => c x ^^ d.val x) (by
      rintro x _ (rfl|rfl)
      · simp [he x,d.property.1 x]
      · simp [hp x,d.property.2 x]) : Circuit e p → Bool)
  let F : (Circuit e p → Bool) ≃ {c // Flips e c ∧ Flips p c} :=
    ⟨fun d => ⟨toggle d,valid d⟩,diff,by
      intro d
      funext q
      induction q using Quot.inductionOn with
      | h x => simp [diff,toggle],
    by
      intro d
      apply Subtype.ext
      funext x
      simp [diff,toggle]⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr F, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), card_bool]

end Alternation

private theorem count_by {B : Type} [Fintype A] [Fintype B] (R : A → B → Prop) :
    (∑ a, card {b // R a b}) = ∑ b, card {a // R a b} := by
  have aux {X : Type} [Fintype X] (p : X → Prop) :
      card {x // p x} = ∑ x, if p x then 1 else 0 := by
    rw [Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  simp_rw [aux]
  exact Finset.sum_comm

private theorem count_when [Fintype A] (R : A → Prop) (k : ℕ) :
    (∑ a, if R a then k else 0) = card {a // R a} * k := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_subtype]

private theorem state_card [Fintype V] (c : Port V r → Bool) :
    card {m : State V r // Flips (localPairs m) c} =
      ∏ v, card {p : Pairing (Slot r) // Flips p (fun i => c (v,i))} := by
  rw [← Fintype.card_pi]
  refine card_congr ⟨fun m v => ⟨m.val v, fun i => m.property (v,i)⟩,
    fun g => ⟨fun v => (g v).val, fun x => (g x.1).property x.2⟩, ?_, ?_⟩ <;> intro <;> rfl

section Slots

private abbrev Yes (c : A → Bool) := {x // c x = true}
private abbrev No (c : A → Bool) := {x // ¬ c x = true}

/-- A compatible pairing is determined by where it sends the true slots. -/
private def across (c : A → Bool) (p : Pairing A) (h : Flips p c) : Yes c ≃ No c where
  toFun i := ⟨p.mate i,by simp [h i.val, i.property]⟩
  invFun i := ⟨p.mate i,by simp [h i.val, i.property]⟩
  left_inv _ := Subtype.ext (p.inv _)
  right_inv _ := Subtype.ext (p.inv _)

private def partner (c : A → Bool) (g : Yes c ≃ No c) (x : A) :=
  if h : c x = true then (g ⟨x,h⟩).val else (g.symm ⟨x,h⟩).val

private theorem partner_flip (c : A → Bool) (g : Yes c ≃ No c) (x : A) :
    c (partner c g x) = !(c x) := by
  unfold partner
  split
  · next h => simp [h, (g ⟨x,h⟩).property]
  · next h => simp [h, (g.symm ⟨x,h⟩).property]

private def fromAcross (c : A → Bool) (g : Yes c ≃ No c) : Pairing A where
  mate := partner c g
  inv x := by
    unfold partner
    by_cases h : c x = true
    · rw [dite_eq_left h,dite_eq_right (g ⟨x,h⟩).property]
      exact congrArg Subtype.val (g.symm_apply_apply ⟨x,h⟩)
    · rw [dite_eq_right h,dite_eq_left (g.symm ⟨x,h⟩).property]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨x,h⟩)
  free x h := by
    have he := partner_flip c g x
    rw [h] at he
    cases eq : c x <;> simp [eq] at he

private def matchEquiv (c : A → Bool) :
    {p : Pairing A // Flips p c} ≃ (Yes c ≃ No c) where
  toFun p := across c p.val p.property
  invFun g := ⟨fromAcross c g,partner_flip c g⟩
  left_inv := by
    rintro ⟨⟨p,hi,hf⟩,h⟩
    apply Subtype.ext
    have inj : Function.Injective (Pairing.mate (A := A)) := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl
    apply inj
    funext x
    simp [fromAcross,partner,across]
  right_inv g := by
    ext i
    simp [across,fromAcross,partner,i.property]

private theorem balance_of_flip {c : Slot r → Bool} {p : Pairing (Slot r)}
    (h : Flips p c) : Balanced c := by
  have he := card_congr (across c p h)
  have hs := card_congr (Equiv.sumCompl (fun x => c x = true))
  rw [card_sum, show card (Slot r) = 2*r from card_fin _] at hs
  unfold Balanced
  unfold Yes No at he
  omega

private theorem count_matches (c : Slot r → Bool) (hc : Balanced c) :
    card {p : Pairing (Slot r) // Flips p c} = r.factorial := by
  have he : card (Yes c) = card (No c) := by
    unfold No Yes
    rw [card_subtype_compl, show card (Slot r) = 2*r from card_fin _]
    unfold Balanced at hc
    omega
  rw [card_congr (matchEquiv c), card_equiv (Fintype.equivOfCardEq he),
    show card (Yes c) = r from hc]

private theorem balanced_card (r : ℕ) :
    card {c : Slot r → Bool // Balanced c} = Nat.choose (2*r) r := by
  let F : (Slot r → Bool) ≃ Finset (Slot r) :=
    ⟨fun c => Finset.univ.filter (fun i => c i = true),
      fun s i => decide (i ∈ s),by intro c; funext i; simp,by intro s; ext; simp⟩
  let G : {c : Slot r → Bool // Balanced c} ≃ {s : Finset (Slot r) // s.card = r} :=
    F.subtypeEquiv (by intro c; simp [Balanced,card_subtype,F])
  rw [card_congr G,card_finset_len,show card (Slot r) = 2*r from card_fin _]

private theorem flip_card (p : Pairing (Slot r)) :
    card {c // Flips p c} = 2 ^ r := by
  obtain ⟨c,hc,_⟩ := reference p p
  let pick : Slot r → Yes c := fun i =>
    if h : c i = true then ⟨i,h⟩ else ⟨p.mate i,by simp [hc i,h]⟩
  have stable (i : Slot r) : pick i = pick (p.mate i) := by
    apply Subtype.ext
    by_cases h : c i = true <;> simp [pick,h,hc i,p.inv i]
  let F : Circuit p p ≃ Yes c :=
    ⟨Quot.lift pick (by rintro i _ (rfl|rfl) <;> exact stable i),
      fun x => Quot.mk _ x.val, by
        intro q
        induction q using Quot.inductionOn with
        | h i =>
          change (Quot.mk _ (pick i).val : Circuit p p) = Quot.mk _ i
          by_cases h : c i = true
          · simp [pick,h]
          · simpa [pick,h] using
              (show (Quot.mk _ (p.mate i) : Circuit p p) = Quot.mk _ i from
                Eq.symm (Quot.sound (Or.inl rfl))),
      by intro i; change pick i.val = i; simp [pick,i.property]⟩
  have h := compatible p p
  rw [Nat.card_congr F, Nat.card_eq_fintype_card, show card (Yes c) = r from
    balance_of_flip hc] at h
  simpa only [and_self] using h

theorem pairing_count (r : ℕ) :
    card (Pairing (Slot r)) * 2 ^ r = Nat.choose (2*r) r * r.factorial := by
  have h := count_by (fun p : Pairing (Slot r) => fun c => Flips p c)
  have aux (c : Slot r → Bool) :
      card {p // Flips p c} = if Balanced c then r.factorial else 0 := by
    split
    · exact count_matches c ‹_›
    · exact card_eq_zero_iff.mpr ⟨fun p => ‹¬Balanced c› (balance_of_flip p.property)⟩
  simp_rw [flip_card,aux] at h
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,count_when,balanced_card] at h
  exact h

end Slots

variable [Fintype V]

theorem sum_moment (e : Pairing (Port V r)) :
    (∑ m : State V r, 2 ^ Nat.card (Circuit e (localPairs m))) =
      Nat.card {c // Eulerian e c} * r.factorial ^ card V := by
  have h := count_by (fun m : State V r => fun c => Flips e c ∧ Flips (localPairs m) c)
  have aux (c : Port V r → Bool) :
      card {m : State V r // Flips e c ∧ Flips (localPairs m) c} =
      if Eulerian e c then r.factorial ^ card V else 0 := by
    split
    · next hc =>
      simp only [hc.1, true_and, state_card]
      simp_rw [fun v => count_matches _ (hc.2 v)]
      simp
    · next hc =>
      apply card_eq_zero_iff.mpr
      refine ⟨fun m => hc ⟨m.property.1,fun v => ?_⟩⟩
      exact balance_of_flip (p := m.val v) (fun i => m.property.2 (v,i))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun m _ => ?_
    simpa only [← Nat.card_eq_fintype_card] using (compatible e (localPairs m)).symm
  · rw [Nat.card_eq_fintype_card, ← count_when]
    refine Finset.sum_congr rfl fun c _ => ?_
    simpa only [← Nat.card_eq_fintype_card] using aux c

theorem orientation_moment (e : Pairing (Port V r)) :
    (Nat.card {c // Eulerian e c} : ℝ) /
        (((Nat.choose (2 * r) r : ℝ) / 2 ^ r) ^ card V) =
    (∑ m : State V r, (2 : ℝ) ^ Nat.card (Circuit e (localPairs m))) /
        (card (State V r) : ℝ) := by
  have hc : 0 < (Nat.choose (2*r) r : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ 2*r by omega)
  have hf : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hp : (card (Pairing (Slot r)) : ℝ) * 2 ^ r =
      (Nat.choose (2*r) r : ℝ) * r.factorial := by exact_mod_cast pairing_count r
  have hs : (∑ m : State V r, (2 : ℝ) ^ Nat.card (Circuit e (localPairs m))) =
      (Nat.card {c // Eulerian e c} : ℝ) * (r.factorial : ℝ) ^ card V := by
    exact_mod_cast sum_moment e
  have hd := (eq_div_iff (show (2 : ℝ) ^ r ≠ 0 from by positivity)).mpr hp
  rw [hs, Fintype.card_fun, Nat.cast_pow, hd, div_pow, div_pow, mul_pow]
  field_simp

end CircuitPorts
