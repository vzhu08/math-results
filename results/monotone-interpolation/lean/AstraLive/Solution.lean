import Mathlib.Topology.Connected.PathConnected

theorem AstraLive.monotoneProductInterpolation
    (X : ℕ → Type) [∀ n, TopologicalSpace (X n)] [∀ n, PathConnectedSpace (X n)]
    (T : Type) [TopologicalSpace T]
    (k : ℕ → ℕ) (hk : Function.Injective k)
    (τ : ((n : ℕ) → X n) → T) (hc : Continuous τ)
    (hd : ∀ u v : (n : ℕ) → X n,
      (∀ n, n ∉ Set.range k → u n = v n) → τ u = τ v)
    (f : ∀ i, T → X (k i) → X i)
    (hf : ∀ i, Continuous (Function.uncurry (f i)))
    (hs : ∀ i (q : X i), ∃ a : X (k i), ∀ t, f i t a = q)
    (hp : ∀ i t (q : X i), IsPathConnected {a : X (k i) | f i t a = q})
    (S : Set ((n : ℕ) → X n))
    (b : ((n : ℕ) → X n) → ((n : ℕ) → X n))
    (hb : ∀ w ∈ S, ∀ i, f i (τ w) (w (k i)) = b w i) :
    ∃ g : ((n : ℕ) → X n) → ((n : ℕ) → X n),
      Continuous g ∧ Function.Surjective g ∧
      (∀ q, IsPathConnected {w | g w = q}) ∧ Set.EqOn g b S := by
  classical
  have fill (Z : ℕ → Type) (d : ∀ n, Z n) (a : ∀ i, Z (k i)) :
      ∃ w : ∀ n, Z n, (∀ i, w (k i) = a i) ∧
        ∀ n, n ∉ Set.range k → w n = d n := by
    have entry (n : ℕ) : ∃ z : Z n,
        (∀ i (e : k i = n), z = Eq.mp (congrArg Z e) (a i)) ∧
        (n ∉ Set.range k → z = d n) := by
      by_cases hn : n ∈ Set.range k
      · obtain ⟨j, rfl⟩ := hn
        refine ⟨a j, ?_, fun h => (h ⟨j, rfl⟩).elim⟩
        intro i e
        have hij : i = j := hk e
        subst i
        rfl
      · exact ⟨d n, fun i e => (hn ⟨i, e⟩).elim, fun _ => rfl⟩
    obtain ⟨w, hw⟩ := Classical.axiomOfChoice entry
    exact ⟨w, fun i => (hw (k i)).1 i rfl, fun n => (hw n).2⟩
  let g : ((n : ℕ) → X n) → ((n : ℕ) → X n) :=
    fun w i => f i (τ w) (w (k i))
  have fibers (q : (n : ℕ) → X n) : IsPathConnected {w | g w = q} := by
    obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun i => hs i (q i))
    have lift_eq (w : (n : ℕ) → X n) (hw : ∀ i, w (k i) = a i) : g w = q := by
      funext i
      change f i (τ w) (w (k i)) = q i
      rw [hw i]
      exact ha i (τ w)
    obtain ⟨u, hu, _⟩ := fill X q a
    refine ⟨u, lift_eq u hu, ?_⟩
    intro v hv
    change g v = q at hv
    obtain ⟨w, hw, hw'⟩ := fill X v a
    obtain ⟨P, hP, hP'⟩ := fill (fun n => Set (X n)) (fun _ => Set.univ)
      (fun i => {a i})
    have p : JoinedIn (Set.univ.pi P) u w := by
      apply JoinedIn.pi
      intro n
      by_cases hn : n ∈ Set.range k
      · obtain ⟨i, rfl⟩ := hn
        rw [hP i, hu i, hw i]
        exact JoinedIn.refl (Set.mem_singleton _)
      · rw [hP' n hn]
        exact isPathConnected_univ.joinedIn _ (Set.mem_univ _) _ (Set.mem_univ _)
    have p' : JoinedIn {x | g x = q} u w := by
      apply p.mono
      intro x hx
      change g x = q
      apply lift_eq
      intro i
      have h := hx (k i) (Set.mem_univ _)
      rw [hP i] at h
      exact Set.mem_singleton_iff.mp h
    obtain ⟨R, hR, hR'⟩ := fill (fun n => Set (X n)) (fun n => {v n})
      (fun i => {z | f i (τ v) z = q i})
    have r : JoinedIn (Set.univ.pi R) w v := by
      apply JoinedIn.pi
      intro n
      by_cases hn : n ∈ Set.range k
      · obtain ⟨i, rfl⟩ := hn
        rw [hR i, hw i]
        exact (hp i (τ v) (q i)).joinedIn _ (ha i (τ v)) _ (congrFun hv i)
      · rw [hR' n hn, hw' n hn]
        exact JoinedIn.refl (Set.mem_singleton _)
    apply p'.trans
    apply r.mono
    intro x hx
    have hτ : τ x = τ v := by
      apply hd
      intro n hn
      have h := hx n (Set.mem_univ _)
      rw [hR' n hn] at h
      exact Set.mem_singleton_iff.mp h
    change g x = q
    funext i
    change f i (τ x) (x (k i)) = q i
    rw [hτ]
    have h := hx (k i) (Set.mem_univ _)
    rw [hR i] at h
    exact h
  refine ⟨g, ?_, ?_, fibers, ?_⟩
  · apply continuous_pi
    intro i
    have pair : Continuous (fun w : (n : ℕ) → X n => (τ w, w (k i))) :=
      hc.prodMk (continuous_apply (A := X) (k i))
    exact (hf i).comp pair
  · intro q
    obtain ⟨w, hw⟩ := (fibers q).nonempty
    exact ⟨w, hw⟩
  · intro w hw
    funext i
    exact hb w hw i
