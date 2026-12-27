import AstraLive.Suzuki

open Finset
open scoped Classical
noncomputable section
namespace SuzukiTransversal
namespace Action
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

abbrev Point (F : Type) := Option (F × F)

def trans (θ : ℕ) (a b : F) : Point F → Point F :=
  Option.map (fun p : F × F => (a + p.1, b + p.2 + a ^ θ * p.1))

def dil (θ : ℕ) (h : F) : Point F → Point F :=
  Option.map (fun p : F × F => (h * p.1, h ^ (θ+1) * p.2))

def norm (θ : ℕ) (a b : F) : F := a ^ (θ+2) + a*b + b ^ θ

def flip (θ : ℕ) : Point F → Point F := fun x =>
  match x with
  | none => some (0, 0)
  | some (a, b) =>
    if a = 0 ∧ b = 0 then none else
      let N := norm θ a b
      some (b / N, a / N)

section Norm

variable (m : ℕ) (hq : Fintype.card F = 2 ^ (2*m + 1))
local notation "θ" => (2 ^ (m+1) : ℕ)
include hq

omit [DecidableEq F] [CharP F 2] in
private lemma theta_sq (a : F) : (a ^ θ) ^ θ = a ^ 2 := by
  have h : θ * θ = Fintype.card F * 2 := by
    rw [hq, ← pow_add, ← pow_succ]
    congr 1
    omega
  rw [← pow_mul, h, pow_mul, FiniteField.pow_card]

omit [DecidableEq F] in
/-- A polynomial identity proving both anisotropy and inversion of the norm. -/
private lemma norm_identity (a b : F) :
    b ^ (θ+2) + a*b*(norm θ a b)^θ + a^θ*(norm θ a b)^2 =
      norm θ a b * (norm θ a b)^θ := by
  have hn : (norm θ a b)^θ =
      a^2 * (a^θ)^2 + a^θ * b^θ + b^2 := by
    unfold norm
    rw [pow_add, add_pow_expChar_pow, add_pow_expChar_pow, mul_pow, mul_pow,
      theta_sq m hq, theta_sq m hq, ← pow_mul a 2, Nat.mul_comm 2, pow_mul]
  rw [hn]
  unfold norm
  rw [pow_add b, pow_add a]
  have ht : (2:F) = 0 := CharTwo.two_eq_zero
  linear_combination (a^θ * a * b * (a^θ * a^2 + b^θ)) * ht

omit [DecidableEq F] in
private lemma norm_ne {a b : F} (hab : ¬(a = 0 ∧ b = 0)) : norm θ a b ≠ 0 := by
  have hp : θ ≠ 0 := pow_ne_zero _ (by decide)
  intro h
  have hn := norm_identity m hq a b
  rw [h, zero_pow hp, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    mul_zero, add_zero, add_zero] at hn
  have hb : b = 0 := by
    by_contra he
    exact pow_ne_zero _ he hn
  rw [norm, hb, mul_zero, zero_pow hp, add_zero, add_zero] at h
  exact hab ⟨by by_contra he; exact pow_ne_zero _ he h, hb⟩

omit [DecidableEq F] in
private lemma norm_flip {a b : F} (hab : ¬(a = 0 ∧ b = 0)) :
    norm θ (b / norm θ a b) (a / norm θ a b) = (norm θ a b)⁻¹ := by
  have hn := norm_ne m hq hab
  have ht := norm_identity m hq a b
  generalize norm θ a b = d at hn ht ⊢
  rw [norm, div_pow, div_pow, pow_add d]
  field_simp
  linear_combination ht

theorem involutive_flip : Function.Involutive (flip θ (F := F)) := by
  rintro (_ | ⟨a,b⟩)
  · simp [flip]
  by_cases h : a = 0 ∧ b = 0
  · simp [flip, h.1, h.2]
  have hn := norm_ne m hq h
  have hn' : ¬(b / norm θ a b = 0 ∧ a / norm θ a b = 0) := by
    simp [div_eq_zero_iff, hn, and_comm, h]
  simp only [flip, ite_eq_right h, ite_eq_right hn', norm_flip m hq h]
  rw [div_inv_eq_mul, div_inv_eq_mul, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]

end Norm

variable {θ : ℕ}

omit [DecidableEq F] [CharP F 2] in
theorem trans_bij (θ : ℕ) (a b : F) : Function.Bijective (trans θ a b) := by
  apply Finite.injective_iff_bijective.mp
  apply Option.map_injective
  rintro ⟨x,y⟩ ⟨x',y'⟩ h
  simp only [Prod.mk.injEq, add_right_inj] at h
  rcases h with ⟨rfl,h⟩
  simp only [add_left_inj, add_right_inj] at h
  rw [h]

omit [Fintype F] [DecidableEq F] in
theorem trans_zero (θ : ℕ) (a b : F) :
    trans θ a (b + a^θ*a) (some (a,b)) = some (0,0) := by
  simp only [trans, Option.map_some, CharTwo.add_self_eq_zero, Option.some.injEq,
    Prod.mk.injEq, true_and]
  rw [add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype F] [DecidableEq F] in
theorem nbr_twice (m : ℕ) (c : F) (u : F × F) (t : F) :
    nbr (2^(m+1)) c (nbr (2^(m+1)) (c+1) u t) t = u := by
  rcases u with ⟨x,y⟩
  simp only [nbr, shift, Prod.mk.injEq, add_pow_expChar_pow, pow_succ t]
  constructor
  · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · have ht : (2:F) = 0 := CharTwo.two_eq_zero
    linear_combination (x^(2^(m+1))*t + (c+1)*t^(2^(m+1))*t) * ht

section Orbit

/-- The given maps can be composed. Only the translations and flip need
to be bijective for the argument. -/
structure Moves (θ : ℕ) (G : (Point F → Point F) → Prop) : Prop where
  ident : G id
  comp : ∀ f g, G f → G g → G (f ∘ g)
  tr : ∀ a b, G (trans θ a b)
  scale : ∀ h, h ≠ 0 → G (dil θ h)
  inv : G (flip θ)
  flip_sq : Function.Involutive (flip θ (F := F))

def Rainbow (color : Point F → Fin 3) (x y z : Point F) : Prop :=
  color x ≠ color y ∧ color x ≠ color z ∧ color y ≠ color z

def Reach (G : (Point F → Point F) → Prop) (color : Point F → Fin 3)
    (x y z : Point F) : Prop :=
  ∃ g, G g ∧ Rainbow color (g x) (g y) (g z)

variable {G : (Point F → Point F) → Prop}
variable (M : Moves θ G) {color : Point F → Fin 3}

include M

omit [Fintype F] [CharP F 2] in
theorem precomp {x y z : Point F} {f : Point F → Point F}
    (hf : G f) (h : Reach G color (f x) (f y) (f z)) : Reach G color x y z := by
  obtain ⟨g,hg,hr⟩ := h
  exact ⟨g ∘ f, M.comp g f hg hf, hr⟩

omit [CharP F 2] in
theorem from_inf (x : Point F) : ∃ g, G g ∧ Function.Bijective g ∧ g none = x := by
  rcases x with _ | ⟨a,b⟩
  · exact ⟨id,M.ident,Function.bijective_id,rfl⟩
  refine ⟨trans θ a b ∘ flip θ, M.comp _ _ (M.tr _ _) M.inv,
    (trans_bij θ a b).comp M.flip_sq.bijective, ?_⟩
  simp [flip, trans]

theorem to_inf (x : Point F) : ∃ g, G g ∧ Function.Injective g ∧ g x = none := by
  rcases x with _ | ⟨a,b⟩
  · exact ⟨id,M.ident,Function.injective_id,rfl⟩
  refine ⟨flip θ ∘ trans θ a (b + a^θ*a), M.comp _ _ M.inv (M.tr _ _),
    M.flip_sq.injective.comp (trans_bij _ _ _).injective, ?_⟩
  rw [Function.comp_apply, trans_zero]
  simp [flip]

omit [Fintype F] [CharP F 2] in
theorem norm_nonvertical
    (h : ∀ c : F, Reach G color none (some (0,0)) (some (1,c)))
    (a b : F) (ha : a ≠ 0) :
    Reach G color none (some (0,0)) (some (a,b)) := by
  apply precomp M (M.scale a⁻¹ (inv_ne_zero ha))
  simpa only [dil, Option.map_none, Option.map_some, mul_zero, inv_mul_cancel₀ ha]
    using h ((a⁻¹)^(θ+1)*b)

omit [Fintype F] [CharP F 2] in
theorem norm_third
    (h : ∀ c : F, Reach G color none (some (0,0)) (some (1,c)))
    (z : Point F) (hz : z ≠ none) (hz' : z ≠ some (0,0)) :
    Reach G color none (some (0,0)) z := by
  rcases z with _ | ⟨a,b⟩
  · exact (hz rfl).elim
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun he => hz' (by rw [he])
    have hn : norm θ 0 b ≠ 0 := by
      rw [norm, zero_pow (by omega : θ+2 ≠ 0), zero_mul, zero_add, zero_add]
      exact pow_ne_zero _ hb
    apply precomp M M.inv
    have hv := norm_nonvertical M h _ (0 / norm θ 0 b) (div_ne_zero hb hn)
    obtain ⟨g,hg,hxy,hxz,hyz⟩ := hv
    refine ⟨g,hg,?_⟩
    simp only [flip, hb, and_false, ite_false, and_self, ite_true]
    exact ⟨Ne.symm hxy, hyz, hxz⟩
  exact norm_nonvertical M h a b ha

theorem norm_second
    (h : ∀ c : F, Reach G color none (some (0,0)) (some (1,c)))
    (y z : Point F) (hy : y ≠ none) (hz : z ≠ none) (hyz : y ≠ z) :
    Reach G color none y z := by
  rcases y with _ | ⟨a,b⟩
  · exact (hy rfl).elim
  let f := trans θ a (b + a^θ*a)
  have hinj : Function.Injective f := (trans_bij _ _ _).injective
  have he : f (some (a,b)) = some (0,0) := trans_zero θ a b
  apply precomp M (M.tr a (b + a^θ*a))
  rw [trans_zero]
  apply norm_third M h (f z)
  · exact hinj.ne hz
  · rw [← he]
    exact hinj.ne hyz.symm

theorem norm_triple
    (h : ∀ c : F, Reach G color none (some (0,0)) (some (1,c)))
    (x y z : Point F) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Reach G color x y z := by
  obtain ⟨f,hf,hinj,hfx⟩ := to_inf M x
  apply precomp M hf
  rw [hfx]
  apply norm_second M h (f y) (f z) _ _ (hinj.ne hyz)
  · rw [← hfx]
    exact hinj.ne hxy.symm
  · rw [← hfx]
    exact hinj.ne hxz.symm

omit [Fintype F] [CharP F 2] in
theorem base_of_edge {g : Point F → Point F} (hg : G g)
    (c : F) (u : F × F) (t : F) (ht : t ≠ 0)
    (edge : Rainbow (color ∘ g) none (some u) (some (nbr θ c u t))) :
    Reach G color none (some (0,0)) (some (1,c)) := by
  refine ⟨g ∘ (trans θ u.1 u.2 ∘ dil θ t), M.comp _ _ hg (M.comp _ _ (M.tr _ _) (M.scale _ ht)), ?_⟩
  rcases u with ⟨a,b⟩
  simpa only [Function.comp_apply, Rainbow, trans, dil, Option.map_none,
    Option.map_some, nbr, shift, mul_zero, zero_mul, add_zero, zero_add, mul_one, add_assoc, mul_comm, add_comm,
    add_left_comm] using edge

end Orbit

section Partition

def size {A : Type} [Fintype A] (color : A → Fin 3) (i : Fin 3) : ℕ :=
  (univ.filter (fun x => color x = i)).card

theorem size_sum {A : Type} [Fintype A] (color : A → Fin 3) (e : Equiv.Perm (Fin 3)) :
    size color (e 0) + size color (e 1) + size color (e 2) = Fintype.card A := by
  have h := Equiv.sum_comp e (size color)
  rw [Fin.sum_univ_three] at h
  rw [h]
  unfold size
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [Field F] [CharP F 2] [DecidableEq F] in
theorem size_pull {color : Point F → Fin 3} {g : Point F → Point F}
    (hg : Function.Bijective g) {i : Fin 3} (hi : color (g none) ≠ i) :
    (univ.filter (fun u => color (g (some u)) = i)).card = size color i := by
  have h : size (color ∘ g) i = size color i := by
    apply card_equiv (Equiv.ofBijective g hg)
    intro a
    simp
  rw [← h, size, card_filter, card_filter, Fintype.sum_option]
  simp only [Function.comp_apply, hi, ite_false, zero_add]

omit [DecidableEq F] in
/-- A smallest color at infinity leaves strictly fewer affine points than
each of the two other colors. Apply the crossing result, reversing the
edge if it came from the second family. -/
theorem edge_of_min (m : ℕ) (cross : Cross F (2^(m+1)))
    {color : Point F → Fin 3} {g : Point F → Point F}
    (hg : Function.Bijective g) (e : Equiv.Perm (Fin 3))
    (h0 : color (g none) = e 0)
    (hmin : ∀ i, size color (e 0) ≤ size color i) (c : F) :
    ∃ u t, t ≠ 0 ∧ Rainbow (color ∘ g) none (some u) (some (nbr (2^(m+1)) c u t)) := by
  let Y := univ.filter fun u => color (g (some u)) = e 1
  let Z := univ.filter fun u => color (g (some u)) = e 2
  have hy : color (g none) ≠ e 1 := h0 ▸ e.injective.ne (by decide : (0:Fin 3) ≠ 1)
  have hz : color (g none) ≠ e 2 := h0 ▸ e.injective.ne (by decide : (0:Fin 3) ≠ 2)
  have hyz : e 1 ≠ e 2 := e.injective.ne (by decide : (1:Fin 3) ≠ 2)
  have hs := size_sum color e
  have hcard : Fintype.card (Point F) = Fintype.card F ^ 2 + 1 := by
    change Fintype.card (Option (F × F)) = _
    rw [Fintype.card_option, Fintype.card_prod, sq]
  rw [hcard] at hs
  have hY : Y.card = size color (e 1) := size_pull hg hy
  have hZ : Z.card = size color (e 2) := size_pull hg hz
  have hminY := hmin (e 1)
  have hminZ := hmin (e 2)
  obtain ⟨u,hu,t,ht,h⟩ := cross c Y Z (by omega) (by omega)
  have hu' : color (g (some u)) = e 1 := (mem_filter.mp hu).2
  rcases h with hv | hv
  · have hv' := (mem_filter.mp hv).2
    refine ⟨u,t,ht,?_⟩
    simp only [Rainbow, Function.comp_apply, hu', hv']
    exact ⟨hy,hz,hyz⟩
  · have hv' := (mem_filter.mp hv).2
    refine ⟨nbr (2^(m+1)) (c+1) u t,t,ht,?_⟩
    rw [nbr_twice]
    simp only [Rainbow, Function.comp_apply, hu', hv']
    exact ⟨hz,hy,hyz.symm⟩

theorem reach_base (m : ℕ) (cross : Cross F (2^(m+1)))
    {G : (Point F → Point F) → Prop} (M : Moves (2^(m+1)) G)
    {color : Point F → Fin 3} (hcolor : Function.Surjective color) (c : F) :
    Reach G color none (some (0,0)) (some (1,c)) := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ (size color) univ_nonempty
  obtain ⟨x,hx⟩ := hcolor i
  obtain ⟨g,hg,hbij,he⟩ := from_inf M x
  let e := Equiv.swap (0 : Fin 3) i
  have h0 : color (g none) = e 0 := by rw [he, hx, Equiv.swap_apply_left]
  have hmin : ∀ j, size color (e 0) ≤ size color j := by
    intro j
    rw [Equiv.swap_apply_left]
    exact hi j (mem_univ j)
  obtain ⟨u,t,ht,h⟩ := edge_of_min m cross hbij e h0 hmin c
  exact base_of_edge M hg c u t ht h

end Partition
end Action
end SuzukiTransversal
end

theorem SuzukiTransversal.of_cross (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [CharP F 2] (m : ℕ) (hm : 0 < m) (hq : Fintype.card F = 2 ^ (2*m + 1))
    (cross : SuzukiTransversal.Cross F (2 ^ (m+1))) :
    let θ := 2 ^ (m+1)
    let Ω := Option (F × F)
    let L := fun a b : F => Option.map (fun p : F × F =>
      (a + p.1, b + p.2 + a ^ θ * p.1))
    let D := fun h : F => Option.map (fun p : F × F =>
      (h * p.1, h ^ (θ+1) * p.2))
    let J : Ω → Ω := fun x => match x with
      | none => some (0, 0)
      | some (a, b) =>
        if a = 0 ∧ b = 0 then none else
          let N := a ^ (θ+2) + a*b + b ^ θ
          some (b / N, a / N)
    ∀ G : (Ω → Ω) → Prop,
      G id → (∀ f g, G f → G g → G (f ∘ g)) →
      (∀ a b, G (L a b)) → (∀ h, h ≠ 0 → G (D h)) → G J →
      ∀ x y z : Ω, x ≠ y → x ≠ z → y ≠ z →
      ∀ color : Ω → Fin 3, Function.Surjective color →
      ∃ g, G g ∧ color (g x) ≠ color (g y) ∧ color (g x) ≠ color (g z) ∧
        color (g y) ≠ color (g z) := by
  -- The proof of Cross handles the positivity hypothesis.
  have _ := hm
  intro θ Ω L D J G hid hcomp hL hD hJ x y z hxy hxz hyz color hcolor
  have M : SuzukiTransversal.Action.Moves θ G :=
    ⟨hid,hcomp,hL,hD,hJ,SuzukiTransversal.Action.involutive_flip m hq⟩
  exact SuzukiTransversal.Action.norm_triple M
    (SuzukiTransversal.Action.reach_base m cross M hcolor) x y z hxy hxz hyz
