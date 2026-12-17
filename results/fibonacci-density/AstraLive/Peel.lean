import AstraLive.Dominance

namespace FibSums.Lacunary

open Finset
noncomputable section

variable {q : ℝ} {u : ℕ → ℝ}

private def remove (j : ℕ) (r : Rep) : Rep := (r.1.erase j,r.2)

private theorem shrinks {v : ℝ} {K n j : ℕ} {r : Rep} (hs : Signed u K v r)
    (hn : r.1.card + r.2.card = n+1) (hj : j ∈ r.1) :
    Signed u K (v-u j) (remove j r) ∧
      (remove j r).1.card + (remove j r).2.card = n := by
  obtain ⟨ha,hb,hd,he⟩ := hs
  have sub := erase_subset j r.1
  refine ⟨⟨⟨(card_le_card sub).trans ha.1,
    fun i hi k hk => ha.2 _ (sub hi) _ (sub hk)⟩,hb,Disjoint.mono_left sub hd,?_⟩,?_⟩
  · dsimp only [remove]
    linarith [sum_erase_add r.1 u hj]
  dsimp only [remove]
  rw [card_erase_of_mem hj]
  have := card_pos.mpr (show r.1.Nonempty from ⟨j,hj⟩)
  omega

private theorem undo {j : ℕ} {r s : Rep} (hr : j ∈ r.1) (hs : j ∈ s.1)
    (he : remove j r = remove j s) : r = s := by
  have h : r.1.erase j = s.1.erase j := congrArg Prod.fst he
  exact Prod.ext (by rw [← insert_erase hr,h,insert_erase hs]) (show (remove j r).2 = (remove j s).2 from congrArg Prod.snd he)

theorem signed_bound (p : Scale q) (h : Growth u q) (n : ℕ) (v : ℝ) (F : Finset Rep)
    (hf : ∀ r ∈ F, Signed u p.K v r ∧ r.1.card + r.2.card = n) :
    F.card ≤ p.L^n := by
  induction n generalizing v F with
  | zero =>
    rw [pow_zero]
    suffices F ⊆ {(∅,∅)} by simpa using card_le_card this
    intro r hr
    obtain ⟨ha,hb⟩ := Nat.add_eq_zero_iff.mp (hf r hr).2
    exact mem_singleton.mpr (Prod.ext (card_eq_zero.mp ha) (card_eq_zero.mp hb))
  | succ n ih =>
    have step (z : ℝ) (hz : 0 ≤ z) (G : Finset Rep)
        (hg : ∀ r ∈ G, Signed u p.K z r ∧ r.1.card + r.2.card = n+1) :
        G.card ≤ p.L^(n+1) := by
      have top (r) (hr : r ∈ G) := leading p h (hg r hr).1
        (by rw [(hg r hr).2]; omega) hz
      have peak_count : (G.image peak).card ≤ p.L := by
        apply window p h z
        intro j hj
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
        exact (top r hr).2
      rw [pow_succ]
      refine le_trans (card_le_mul_card_image (f := peak) G (p.L^n) ?_)
        (Nat.mul_le_mul_left _ peak_count)
      intro j _
      let T := G.filter (fun r => peak r = j)
      have present (r) (hr : r ∈ T) : j ∈ r.1 := by
        obtain ⟨hr',he⟩ := mem_filter.mp hr
        rw [← he]
        exact (top r hr').1
      have inj : Set.InjOn (remove j) ↑T :=
        fun r hr s hs => undo (present r hr) (present s hs)
      change T.card ≤ _
      rw [← card_image_iff.mpr inj]
      apply ih (z-u j)
      intro a ha
      obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
      obtain ⟨hs,hn⟩ := hg r (mem_filter.mp hr).1
      exact shrinks hs hn (present r hr)
    rcases le_total 0 v with hv|hv
    · exact step v hv F hf
    have inj : Function.Injective (Prod.swap : Rep → Rep) := fun r s e =>
      (Prod.swap_swap r).symm.trans ((congrArg Prod.swap e).trans (Prod.swap_swap s))
    rw [← card_image_of_injective F inj]
    apply step (-v) (neg_nonneg.mpr hv)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨h₁,h₂,hd,he⟩,hn⟩ := hf r hr
    exact ⟨⟨h₂,h₁,hd.symm,by simpa only [Prod.fst_swap,Prod.snd_swap,neg_sub] using (congrArg Neg.neg he)⟩,(Nat.add_comm _ _).trans hn⟩

end
end FibSums.Lacunary
