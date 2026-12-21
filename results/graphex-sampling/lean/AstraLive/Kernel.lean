import AstraLive.Model
import Mathlib.Tactic.Ring

noncomputable section
namespace VertexSample
open Finset

namespace KernelAux

/-- Independent sampling on an ambient vertex set. No positivity is needed. -/
def B (p : ℝ) (s : Finset ℕ) (F : Finset ℕ → ℝ) : ℝ :=
  ∑ U ∈ s.powerset, p ^ U.card * (1-p) ^ (s.card - U.card) * F U

theorem B_congr (p : ℝ) (s : Finset ℕ) {F H : Finset ℕ → ℝ}
    (h : ∀ U ⊆ s, F U = H U) : B p s F = B p s H := by
  unfold B
  refine sum_congr rfl fun U hU => ?_
  rw [h U (mem_powerset.mp hU)]

theorem B_empty (p : ℝ) (F : Finset ℕ → ℝ) : B p ∅ F = F ∅ := by
  simp [B]

theorem B_insert (p : ℝ) {a : ℕ} {s : Finset ℕ} (ha : a ∉ s)
    (F : Finset ℕ → ℝ) :
    B p (insert a s) F =
      (1-p) * B p s F + p * B p s (fun U => F (insert a U)) := by
  have dis : Disjoint s.powerset (s.powerset.image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro U hU h
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact ha (mem_powerset.mp hU (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (↑s.powerset : Set (Finset ℕ)) := by
    apply (insert_injOn_notMem a).mono
    exact fun _ h => notMem_of_mem_powerset_of_notMem h ha
  unfold B
  rw [powerset_insert, sum_union dis, sum_image inj, card_insert_of_notMem ha,
    mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun U hU => ?_
    have hc := card_le_card (mem_powerset.mp hU)
    rw [show s.card + 1 - U.card = s.card - U.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun U hU => ?_
    rw [card_insert_of_notMem (notMem_of_mem_powerset_of_notMem hU ha),
      Nat.add_sub_add_right, pow_succ]
    ring

theorem B_linear (p a b : ℝ) (s : Finset ℕ) (F H : Finset ℕ → ℝ) :
    B p s (fun U => a * F U + b * H U) = a * B p s F + b * B p s H := by
  unfold B
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem B_const (p c : ℝ) (s : Finset ℕ) : B p s (fun _ => c) = c := by
  induction s using Finset.induction_on with
  | empty => rw [B_empty]
  | @insert a s ha ih => rw [B_insert p ha, ih]; ring

theorem B_one (s : Finset ℕ) (F : Finset ℕ → ℝ) : B 1 s F = F s := by
  induction s using Finset.induction_on generalizing F with
  | empty => rw [B_empty]
  | @insert a s ha ih => simp only [B_insert 1 ha, sub_self, zero_mul, zero_add, one_mul, ih]

/-- Coordinates not used by the test can be summed out, even with signed weights. -/
theorem B_ignore (p : ℝ) {s t : Finset ℕ} (ht : t ⊆ s) (F : Finset ℕ → ℝ)
    (hi : ∀ a ∉ t, ∀ U, F (insert a U) = F U) : B p s F = B p t F := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : t = s
    · rw [h]
    obtain ⟨a, ha, hsub⟩ := ssubset_iff_exists_subset_erase.mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨ht,h⟩)
    have he := ih _ (erase_ssubset ha) hsub
    have hf : (fun U => F (insert a U)) = F := funext (hi a (subset_erase.mp hsub).2)
    calc
      B p s F = B p (insert a (s.erase a)) F := by rw [insert_erase ha]
      _ = _ := by rw [B_insert p (notMem_erase _ _), hf, he]; ring

theorem B_comp (p q : ℝ) (s : Finset ℕ) (F : Finset ℕ → ℝ) :
    B p s (fun U => B q U F) = B (p*q) s F := by
  induction s using Finset.induction_on generalizing F with
  | empty => rw [B_empty, B_empty, B_empty]
  | @insert a s ha ih =>
    have hi : B p s (fun U => B q (insert a U) F) =
        B p s (fun U => (1-q) * B q U F + q * B q U (fun T => F (insert a T))) := by
      refine B_congr p s ?_
      intro U hU
      exact B_insert q (notMem_mono hU ha) F
    rw [B_insert p ha, B_insert (p*q) ha, hi,
      B_linear p (1-q) q s (fun U => B q U F) (fun U => B q U (fun T => F (insert a T))),
      ih, ih]
    ring

theorem verts_edge {G : Graph} {e : Finset ℕ} (he : e ∈ G) : e ⊆ verts G :=
  fun _ hv => mem_biUnion.mpr ⟨e,he,hv⟩

theorem verts_induced (G : Graph) (S : Finset ℕ) : verts (induced G S) ⊆ S := by
  exact biUnion_subset.mpr fun _ he => (mem_filter.mp he).2

theorem ignore_vertex {E : Finset ℕ} {a : ℕ} (ha : a ∉ E) (U : Finset ℕ) :
    E ⊆ insert a U ↔ E ⊆ U := by
  refine ⟨fun h x hx => ?_, fun h => h.trans (subset_insert _ _)⟩
  exact (mem_insert.mp (h hx)).resolve_left (fun heq => ha (heq ▸ hx))

theorem K_ambient (p : ℝ) (f : Obs) (G : Graph) {s : Finset ℕ}
    (hs : verts G ⊆ s) : K p f G = B p s (fun U => f (induced G U)) := by
  refine (B_ignore p hs (fun U => f (induced G U)) ?_).symm
  intro a ha U
  apply congrArg f
  apply filter_congr
  intro e he
  exact ignore_vertex (notMem_mono (verts_edge he) ha) U

end KernelAux
open KernelAux

theorem K_comp (p q : ℝ) (f : Obs) (G : Graph) :
    K p (K q f) G = K (p*q) f G := by
  refine Eq.trans ?_ (B_comp p q (verts G) (fun U => f (induced G U)))
  refine B_congr p (verts G) (F := fun U => K q f (induced G U)) ?_
  intro U _
  rw [K_ambient q f _ (verts_induced G U)]
  refine B_congr q U ?_
  intro T hT
  apply congrArg f
  unfold induced
  rw [filter_filter]
  exact filter_congr fun e _ => ⟨And.right, fun h => ⟨h.trans hT, h⟩⟩

theorem K_one (f : Obs) (G : Graph) : K 1 f G = f G := by
  have h : induced G (verts G) = G := filter_true_of_mem fun _ he => verts_edge he
  exact (B_one (verts G) (fun U => f (induced G U))).trans (congrArg f h)

theorem K_const (p c : ℝ) (G : Graph) : K p (fun _ => c) G = c :=
  B_const p c (verts G)

theorem K_trim (p : ℝ) (f : Obs) (r : ℕ) (G : Graph) :
    K p (fun H => f (trim r H)) G = K p f (trim r G) := by
  have h : verts (trim r G) ⊆ verts G :=
    biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)
  rw [K_ambient p f _ h]
  unfold K B trim induced
  simp_rw [filter_comm (p := fun e : Finset ℕ => e.card ≤ r)]

namespace KernelAux

theorem rename_verts (σ : Equiv.Perm ℕ) (G : Graph) :
    verts (rename σ G) = (verts G).image σ := by
  unfold verts rename
  rw [image_biUnion, biUnion_image]
  rfl

theorem rename_induced (σ : Equiv.Perm ℕ) (G : Graph) (U : Finset ℕ) :
    induced (rename σ G) (U.image σ) = rename σ (induced G U) := by
  unfold induced rename
  rw [filter_image]
  simp only [image_subset_image_iff σ.injective]

/-- Probability of retaining every vertex of a fixed edge. -/
theorem B_edge (p : ℝ) {e s : Finset ℕ} (he : e ⊆ s) :
    B p s (fun U => if e ⊆ U then 1 else 0) = p ^ e.card := by
  rw [B_ignore p he _ (fun a ha U => by simp only [ignore_vertex ha U])]
  unfold B
  rw [sum_eq_single e]
  · simp
  · intro U hU hne
    have h : ¬ e ⊆ U := fun h => hne (Subset.antisymm (mem_powerset.mp hU) h)
    simp [h]
  · simp

end KernelAux

theorem K_inv (p : ℝ) {f : Obs} (hf : InvTest f) : InvTest (K p f) := by
  intro σ G
  unfold K
  rw [rename_verts, powerset_image, sum_image (image_injective σ.injective).injOn]
  refine sum_congr rfl fun U _ => ?_
  rw [card_image_of_injective _ σ.injective, card_image_of_injective _ σ.injective,
    rename_induced, hf]

theorem order_inv (σ : Equiv.Perm ℕ) (G : Graph) :
    (verts (rename σ G)).card = (verts G).card := by
  rw [rename_verts, card_image_of_injective _ σ.injective]

theorem trim_inv (r : ℕ) (σ : Equiv.Perm ℕ) (G : Graph) :
    trim r (rename σ G) = rename σ (trim r G) := by
  unfold trim rename
  rw [filter_image]
  simp only [card_image_of_injective _ σ.injective]

theorem K_survive (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (r : ℕ)
    (G : Graph) (hG : rankLE r G) :
    p^r * (verts G).card ≤ K p (fun H => ((verts H).card : ℝ)) G := by
  have hcount (U : Finset ℕ) :
      ((verts (induced G U)).card : ℝ) =
      ∑ v ∈ verts G, if v ∈ verts (induced G U) then (1 : ℝ) else 0 := by
    have hsub : verts (induced G U) ⊆ verts G :=
      biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)
    rw [sum_boole, filter_mem_eq_of_subset hsub]
  have hconst : p^r * (verts G).card = ∑ _v ∈ verts G, p^r := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
  unfold K
  simp_rw [hcount, mul_sum]
  rw [sum_comm, hconst]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨e, he, hve⟩ := mem_biUnion.mp hv
  refine (pow_le_pow_of_le_one hp.le hp' (hG e he)).trans ?_
  rw [← B_edge p (verts_edge he)]
  refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hp') _))
  by_cases h : e ⊆ U
  · have hsurv : v ∈ verts (induced G U) :=
      mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he,h⟩, hve⟩
    simp [h, hsurv]
  · by_cases hsurv : v ∈ verts (induced G U) <;> simp [h, hsurv]

end VertexSample
