import AstraLive.Transfer

noncomputable section
open Filter Finset
namespace VertexSample
namespace RankAux

theorem expect_le {μ : Dist} (hμ : Law μ) {f g : Obs} (hf : Bdd f) (hg : Bdd g)
    (h : ∀ G, f G ≤ g G) : μ f ≤ μ g := by
  simpa using hμ.compare hf hg hg 0 (fun G _ => by simpa using h G)

theorem large_test (r : ℕ) : Test (large r) := by
  constructor
  · intro σ G
    have hr : rankLE r (rename σ G) ↔ rankLE r G := by
      simp only [rankLE, rename, forall_mem_image, card_image_of_injective _ σ.injective]
    by_cases h : rankLE r G
    · simp [large,h,hr.mpr h]
    · simp [large,h,mt hr.mp h]
  · intro G
    unfold large
    split <;> simp

theorem large_bdd (r : ℕ) : Bdd (large r) :=
  ⟨(large_test r).1,1,(large_test r).2⟩

theorem large_anti {r R : ℕ} (h : r ≤ R) (G : Graph) : large R G ≤ large r G := by
  unfold large
  split
  · split <;> simp
  · rename_i hn
    have hnr : ¬rankLE r G := fun hr => hn (fun e he => (hr e he).trans h)
    rw [ite_eq_right hnr]

theorem large_tail (r : ℕ) (G : Graph) : large r G ≤ tail r G := by
  unfold large tail
  by_cases h : r < (verts G).card
  · rw [ite_eq_left h]
    split <;> simp
  · have hr : rankLE r G := fun _ he =>
      (card_le_card (KernelAux.verts_edge he)).trans (le_of_not_gt h)
    rw [ite_eq_left hr, ite_eq_right h]

theorem rank_tight {μ : Dist} (hμ : Law μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r, μ (large r) ≤ ε := by
  obtain ⟨r,hr⟩ := hμ.tight ε hε
  exact ⟨r,(expect_le hμ (large_bdd r) (TransferAux.tail_bdd r) (large_tail r)).trans hr⟩

theorem trim_eq {r : ℕ} {G : Graph} (h : rankLE r G) : trim r G = G :=
  filter_true_of_mem h

theorem project_ranked (r : ℕ) (μ : Dist) : Ranked r (project r μ) := by
  intro f _
  have hid (G : Graph) : trim r (trim r G) = trim r G :=
    trim_eq fun _ he => (mem_filter.mp he).2
  simp only [project, hid]

theorem project_law (r : ℕ) {μ : Dist} (hμ : Law μ) : Law (project r μ) := by
  constructor
  · exact hμ.const
  · intro f g h hf hg hh c hcomp
    refine hμ.compare (TransferAux.trim_bdd r hf) (TransferAux.trim_bdd r hg)
      (TransferAux.trim_bdd r hh) c ?_
    intro G hG
    exact hcomp (trim r G) (fun h0 => hG (mem_filter.mp h0).1)
  · intro ε hε
    obtain ⟨m,hm⟩ := hμ.tight ε hε
    have ht := TransferAux.tail_bdd m
    refine ⟨m,(expect_le hμ (TransferAux.trim_bdd r ht) ht ?_).trans hm⟩
    intro G
    have hsub : verts (trim r G) ⊆ verts G :=
      biUnion_subset_biUnion_of_subset_left id (filter_subset _ _)
    unfold tail
    split
    · rename_i hi
      rw [ite_eq_left (hi.trans_le (card_le_card hsub))]
    · split <;> simp

theorem project_sample {p : ℝ} {a : ℕ → Dist} {μ : Dist}
    (hc : TV (fun n => sample p (a n)) (sample p μ)) (r : ℕ) :
    TV (fun n => sample p (project r (a n))) (sample p (project r μ)) := by
  intro C hC ε hε
  refine (hc C hC ε hε).mono ?_
  intro n hn f hi hf
  have htrim := (TransferAux.trim_bdd r (f := f) ⟨hi,C,hf⟩).1
  have h := hn (fun G => f (trim r G)) htrim (fun G => hf _)
  have heq : K p (fun G => f (trim r G)) = (fun G => K p f (trim r G)) :=
    funext (K_trim p f r)
  simpa only [sample,project,heq] using h

/-- Off the exceptional event the test is unchanged. -/
theorem project_error {μ : Dist} (hμ : Law μ) (r : ℕ) {C : ℝ}
    (f : Obs) (hi : InvTest f) (hf : ∀ G, |f G| ≤ C) :
    |μ f - project r μ f| ≤ 2*C * μ (large r) := by
  have hb : Bdd f := ⟨hi,C,hf⟩
  have ht := TransferAux.trim_bdd r hb
  have hh (G : Graph) : |f G - f (trim r G)| ≤ 2*C * large r G := by
    unfold large
    split
    · rename_i hr
      simp [trim_eq hr]
    · rw [mul_one]
      exact (abs_sub _ _).trans (by linarith only [hf G, hf (trim r G)])
  have h1 := hμ.compare hb ht (large_bdd r) (2*C)
    (fun G _ => by linarith only [(abs_le.mp (hh G)).2])
  have h2 := hμ.compare ht hb (large_bdd r) (2*C)
    (fun G _ => by linarith only [(abs_le.mp (hh G)).1])
  unfold project
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem tv_tight_rank {a : ℕ → Dist} {μ : Dist} (hμ : Law μ) (h : TV a μ) :
    TightRank a := by
  intro ε hε
  obtain ⟨r,hr⟩ := rank_tight hμ (half_pos hε)
  refine ⟨r,(h 1 zero_lt_one _ (half_pos hε)).mono ?_⟩
  intro n hn
  have hh := (abs_le.mp (hn _ (large_test r).1 (large_test r).2)).2
  linarith only [hr,hh]

theorem of_project {a : ℕ → Dist} {μ : Dist} (ha : ∀ n, Law (a n))
    (hμ : Law μ) (h : TightRank a)
    (hp : ∀ r, TV (fun n => project r (a n)) (project r μ)) : TV a μ := by
  intro C hC ε hε
  have h8 : 0 < 8*C := by linarith
  let δ := ε / (8*C)
  have hd : 0 < δ := div_pos hε h8
  have heq : 8*C * δ = ε := mul_div_cancel₀ _ h8.ne'
  obtain ⟨r,hr⟩ := h δ hd
  obtain ⟨s,hs⟩ := rank_tight hμ hd
  let R := max r s
  have hlim : μ (large R) ≤ δ :=
    (expect_le hμ (large_bdd R) (large_bdd s) (large_anti (le_max_right _ _))).trans hs
  refine (hr.and (hp R C hC _ (half_pos hε))).mono ?_
  rintro n ⟨hn,hn'⟩ f hi hf
  have hseq : a n (large R) ≤ δ :=
    (expect_le (ha n) (large_bdd R) (large_bdd r) (large_anti (le_max_left _ _))).trans hn
  have h2 : 0 ≤ 2*C := by linarith
  have hleft := (project_error (ha n) R f hi hf).trans (mul_le_mul_of_nonneg_left hseq h2)
  have hright := (project_error hμ R f hi hf).trans (mul_le_mul_of_nonneg_left hlim h2)
  have hmid : |project R (a n) f - project R μ f| ≤ ε/2 := hn' _ hi hf
  rw [abs_le] at hleft hright hmid ⊢
  constructor <;> linarith only [hleft.1,hleft.2,hright.1,hright.2,hmid.1,hmid.2,heq]

end RankAux

/-- The interval restriction on p is used by bounded-rank inversion.
The reduction itself only uses commutation with rank truncation. -/
theorem remove_rank {p : ℝ} (_hp : 0 < p) (_hp' : p ≤ 1)
    (invert : ∀ (r : ℕ) (a : ℕ → Dist) (μ : Dist), (∀ n, Law (a n)) → Law μ →
      (∀ n, Ranked r (a n)) → Ranked r μ →
      TV (fun n => sample p (a n)) (sample p μ) → TV a μ)
    (a : ℕ → Dist) (μ : Dist) (ha : ∀ n, Law (a n)) (hμ : Law μ)
    (hc : TV (fun n => sample p (a n)) (sample p μ)) :
    TV a μ ↔ TightRank a := by
  refine ⟨RankAux.tv_tight_rank hμ, fun h => RankAux.of_project ha hμ h ?_⟩
  intro r
  exact invert r (fun n => project r (a n)) (project r μ)
    (fun n => RankAux.project_law r (ha n)) (RankAux.project_law r hμ)
    (fun n => RankAux.project_ranked r _) (RankAux.project_ranked r _)
    (RankAux.project_sample hc r)

end VertexSample
