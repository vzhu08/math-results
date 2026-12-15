import AstraLive.Clique

namespace Nussbaum

variable {G : Type} [AddCommGroup G] {n : ℕ} {F : G → Face n}
  {D : Set G} {C : Finset G} {t u g g' : G} {y : G → Vertex n}

/- Change exactly the bits free in g but prescribed by one of its twins. -/
open scoped Classical in
noncomputable def replica (F : G → Face n) (D : Set G)
    (g : G) (x : Vertex n) : Vertex n := fun i =>
  if F g i = none ∧ ∃ b, Fixed F (Period D) g i b then !(x i) else x i

theorem flip_twice (x : Vertex n) :
    replica F D g (replica F D g x) = x := by
  funext i
  unfold replica
  split <;> simp

theorem fit_replica {x : Vertex n} (hf : Fits (F g) x) :
    Fits (F g) (replica F D g x) := by
  intro i b he
  simp [replica, he, hf i b he]

theorem Covers.replica_free (hy : Covers F C y) (hc : Largest D C) (hg : Graph F D)
    (hm : g - t ∈ C) (hm' : g' - u ∈ C) (hp : g' - g ∈ Period D)
    (eq : replica F D g (y t) = replica F D g' (y u)) (i : Fin n)
    (hf : F g i = none) : F g' i = none := by
  cases he : F g' i with
  | none => rfl
  | some b =>
    have hb : Fixed F (Period D) g i b := ⟨g', hp, he⟩
    have ht := hy.class_fit hc hg hm hp i b he
    have hu := hy.class_fit hc hg hm' (u := g') (by simp) i b he
    have e := congrFun eq i
    have ex : ∃ v, Fixed F (Period D) g i v := ⟨_, hb⟩
    simp only [replica, ite_eq_left (And.intro hf ex), ht] at e
    simp [he, hu] at e

theorem Covers.decode (hy : Covers F C y) (hc : Largest D C) (hg : Graph F D)
    (inj : Function.Injective F)
    (hm : g - t ∈ C) (hm' : g' - u ∈ C) (hp : g' - g ∈ Period D)
    (eq : replica F D g (y t) = replica F D g' (y u)) :
    g = g' ∧ y t = y u := by
  have hp' : g - g' ∈ Period D := by simpa using (Period D).neg_mem hp
  have ee : g = g' := inj (free_ext ((hg g g').mpr (hg.period_sub hp))
    (fun i => ⟨hy.replica_free hc hg hm hm' hp eq i, hy.replica_free hc hg hm' hm hp' eq.symm i⟩))
  subst g'
  exact ⟨rfl, by simpa only [flip_twice] using congrArg (replica F D g) eq⟩

end Nussbaum
