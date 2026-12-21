import AstraLive.Edge
import AstraLive.Survival

/-! Transfer of marked circuit weights across a uniform retained set. -/

noncomputable section
open scoped Classical
open Fintype
namespace CircuitPorts
variable {A V : Type} {r : ℕ}

private def markLift {B : Type} (e : Pairing A) (p : A → A) (f : A → B)
    (he : ∀ x, f x = f (e.mate x)) (hp : ∀ x, f x = f (p x)) :
    Chain e p → B := by
  refine Quot.lift f ?_
  intro x y h
  rcases h with h | h
  · exact (he x).trans (congrArg f h)
  · exact (hp x).trans (congrArg f h)

theorem mark_transfer [Fintype V] (e : Pairing (Port V r)) (m : State V r) (T : Finset V)
    (g : Pairing (Port (↥T) r))
    (hg : Induced e T (fun v => m v.val) g) :
    ∃ F : (Circuit e (localPairs m) → Bool) ≃
        (Closed e T (fun v => m v.val) → Bool) ×
        (Circuit g (localPairs (fun v : ↥T => m v.val)) → Bool),
      ∀ c (v : ↥T), visits e m c v.val =
        visits g (fun w => m w.val) (F c).2 v := by
  let o : State {v // v ∉ T} r := fun v => m v.val
  let i : State (↥T) r := fun v => m v.val
  let p := expose T o
  let L := link e p
  let endChain : Port (↥T) r → Chain e p := fun x => L (embed T x)
  let full : Port V r → Circuit e (localPairs m) := fun x => Quot.mk _ x
  let small : Port (↥T) r → Circuit g (localPairs i) := fun x => Quot.mk _ x
  have hout (x : Port V r) (hx : x.1 ∉ T) :
      p x = (localPairs m).mate x := by
    simp only [p, expose, dite_eq_right hx, o, localPairs]
  -- Every exposed chain lies in a single full circuit.
  let merge : Chain e p → Circuit e (localPairs m) :=
    markLift e p full
      (fun x => Quot.sound (Or.inl rfl))
      (by
        intro x
        by_cases hx : x.1 ∈ T
        · simp only [p, expose, dite_eq_left hx]
        · rw [hout x hx]
          exact Quot.sound (Or.inr rfl))
  -- Embedding a retained port determines a full circuit.
  let retain : Circuit g (localPairs i) → Circuit e (localPairs m) :=
    markLift g (localPairs i).mate (fun x => full (embed T x))
      (by
        intro x
        have he : endChain x = endChain (g.mate x) :=
          (hg x (g.mate x)).mpr (Or.inr rfl)
        exact congrArg merge he)
      (fun x => Quot.sound (Or.inr rfl))
  let splitMark : (Circuit e (localPairs m) → Bool) →
      (Closed e T o → Bool) × (Circuit g (localPairs i) → Bool) :=
    fun c => (fun q => c (merge q.val), fun z => c (retain z))
  have hinj : Function.Injective splitMark := by
    intro c d h
    have agree (q : Chain e p) : c (merge q) = d (merge q) := by
      by_cases hq : ∃ x, endChain x = q
      · obtain ⟨x, rfl⟩ := hq
        exact congrFun (congrArg Prod.snd h) (small x)
      · exact congrFun (congrArg Prod.fst h) ⟨q, hq⟩
    funext z
    obtain ⟨x, rfl⟩ := Quot.mk_surjective z
    exact agree (L x)
  have hsurj : Function.Surjective splitMark := by
    rintro ⟨a, b⟩
    -- Give each chain its closed color or the color of a free end.
    let paint (q : Chain e p) : Bool :=
      if h : ∃ x, endChain x = q then b (small (Classical.choose h))
      else a ⟨q, h⟩
    have onEnd (x : Port (↥T) r) : paint (endChain x) = b (small x) := by
      have h : ∃ y, endChain y = endChain x := ⟨x, rfl⟩
      unfold paint
      rw [dite_eq_left h]
      apply congrArg b
      rcases (hg (Classical.choose h) x).mp (Classical.choose_spec h) with he | he
      · exact congrArg small he
      · exact Quot.sound (Or.inl he)
    have edgeColor (x : Port V r) : paint (L x) = paint (L (e.mate x)) := by
      have he : L x = L (e.mate x) := Quot.sound (Or.inl rfl)
      exact congrArg paint he
    have localColor (x : Port V r) :
        paint (L x) = paint (L ((localPairs m).mate x)) := by
      by_cases hx : x.1 ∈ T
      · let y : Port (↥T) r := (⟨x.1, hx⟩, x.2)
        change paint (endChain y) = paint (endChain ((localPairs i).mate y))
        rw [onEnd y, onEnd ((localPairs i).mate y)]
        have hy : small y = small ((localPairs i).mate y) :=
          Quot.sound (Or.inr rfl)
        exact congrArg b hy
      · have he : L x = L ((localPairs m).mate x) :=
          Quot.sound (Or.inr (hout x hx))
        exact congrArg paint he
    let c : Circuit e (localPairs m) → Bool :=
      markLift e (localPairs m).mate (fun x => paint (L x)) edgeColor localColor
    have hmerge (q : Chain e p) : c (merge q) = paint q := by
      obtain ⟨x, rfl⟩ := Quot.mk_surjective q
      rfl
    refine ⟨c, ?_⟩
    apply Prod.ext
    · funext z
      obtain ⟨q, hq⟩ := z
      change c (merge q) = a ⟨q, hq⟩
      have hn : ¬ ∃ x, endChain x = q := hq
      rw [hmerge q]
      unfold paint
      rw [dite_eq_right hn]
    · funext z
      obtain ⟨x, rfl⟩ := Quot.mk_surjective z
      exact onEnd x
  refine ⟨Equiv.ofBijective splitMark ⟨hinj, hsurj⟩, ?_⟩
  intro c v
  rfl


variable [Fintype V]

def traceWeight (e : Pairing (Port V r)) (m : State V r) (T : Finset V) (b : ℝ) : ℝ :=
  ∑ c : Circuit e (localPairs m) → Bool,
    Real.exp (-b * ∑ v ∈ T, visits e m c v)

instance [Finite A] (e : Pairing A) (p : A → A) : Finite (Chain e p) :=
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

instance (e : Pairing (Port V r)) (T : Finset V) (o : State {v // v ∉ T} r) :
    Fintype (Closed e T o) :=
  Fintype.ofFinite {q : Chain e (expose T o) // ¬ ∃ x, link e (expose T o) (embed T x) = q}

private theorem transfer_weight (e : Pairing (Port V r)) (m : State V r) (T : Finset V)
    (g : Pairing (Port (↥T) r))
    (hg : Induced e T (fun v => m v.val) g) (b : ℝ) :
    traceWeight e m T b = (2 : ℝ) ^ Nat.card (Closed e T (fun v => m v.val)) *
      ∑ c : Circuit g (localPairs (fun v : ↥T => m v.val)) → Bool,
        Real.exp (-b * ∑ v : ↥T, visits g (fun w => m w.val) c v) := by
  obtain ⟨F,hF⟩ := mark_transfer e m T g hg
  unfold traceWeight
  let weight := fun c : Circuit g (localPairs (fun v : ↥T => m v.val)) → Bool =>
    Real.exp (-b * ∑ v : ↥T, visits g (fun w => m w.val) c v)
  refine (Fintype.sum_equiv F _ (fun u => weight u.2) ?_).trans ?_
  · intro c
    rw [Finset.sum_subtype T (p := fun v => v ∈ T) (fun _ => Iff.rfl)]
    simp_rw [hF]
    rfl
  · rw [Fintype.sum_prod_type]
    simp [Nat.card_eq_fintype_card, weight]

private theorem transfer_average (e : Pairing (Port V r)) (T : Finset V)
    (G : State {v // v ∉ T} r → Pairing (Port (↥T) r))
    (hG : ∀ o, Induced e T o (G o)) (b : ℝ) :
    (∑ o : State {v // v ∉ T} r, (2 : ℝ) ^ Nat.card (Closed e T o) * Q (G o) b) /
      card (State {v // v ∉ T} r) =
    (∑ m : State V r, traceWeight e m T b) / card (State V r) := by
  let splitV : State V r ≃ State {v // v ∉ T} r × State (↥T) r :=
    (Equiv.piEquivPiSubtypeProd (fun v => v ∈ T) (fun _ => Pairing (Slot r))).trans
      (Equiv.prodComm _ _)
  let w := fun u : State {v // v ∉ T} r × State (↥T) r =>
    (2 : ℝ) ^ Nat.card (Closed e T u.1) *
      ∑ c : Circuit (G u.1) (localPairs u.2) → Bool,
        Real.exp (-b * ∑ v, visits (G u.1) u.2 c v)
  have hw : (∑ m : State V r, traceWeight e m T b) = ∑ u, w u :=
    Fintype.sum_equiv splitV _ w fun m => transfer_weight e m T _ (hG _) b
  rw [hw, Fintype.sum_prod_type, card_congr splitV, card_prod, Nat.cast_mul]
  simp only [Q, w, div_eq_mul_inv, mul_inv_rev, ← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
  congr! 8

theorem smoothing (e : Pairing (Port V r)) (a b : ℝ) (t : ℕ)
    (ht : t ≤ card V) (hb : 0 ≤ b)
    (hscale : card V * a ≤ t * b * (1 - (r : ℝ) * b / 2)) :
    ∃ G : (T : Finset V) → State {v // v ∉ T} r → Pairing (Port (↥T) r),
      (∀ T o, Induced e T o (G T o)) ∧
      (∑ T ∈ (Finset.univ : Finset V).powersetCard t,
        (∑ o : State {v // v ∉ T} r, (2 : ℝ) ^ Nat.card (Closed e T o) * Q (G T o) b) /
          card (State {v // v ∉ T} r)) ≤ (Nat.choose (card V) t : ℝ) * Q e a := by
  choose G hG using fun (T : Finset V) (o : State {v // v ∉ T} r) => exists_induced e T o
  refine ⟨G,hG,?_⟩
  simp_rw [fun T => transfer_average e T (G T) (hG T) b]
  simp only [Q, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold traceWeight
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ =>
    CircuitSample.sample_penalty (visits e m c) r a b t ht
      (fun v => (visits_bounds e m c v).1) (fun v => (visits_bounds e m c v).2) hb hscale

end CircuitPorts
