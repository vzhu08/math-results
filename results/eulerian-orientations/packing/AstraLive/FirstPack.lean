import AstraLive.Induct

/-! A first descent window with adjustable upper length for the old packing.
Only this window changes. All subsequent scales use PortScale.descend. -/

noncomputable section
open scoped Classical
open CircuitPorts PortLink Finset Real
namespace PortScale

variable {V : Type} [Fintype V] {r : ℕ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private theorem pack_window (X n A : ℕ) (q : ℝ) (hx : 512 ≤ X)
    (hn : X^100 ≤ n) (hn' : n ≤ 2*X^100) (hq : 3 ≤ q) (hd : q+1 ≤ X)
    (lo : X^2 ≤ A) (hi : A ≤ X^10) :
    0 < A ∧ 2*A-1+1 = 2*A ∧
    ((X*(2*A-1) : ℕ):ℝ) ≤ (X:ℝ)^12 ∧ (n:ℝ) ≤ q^A ∧
    q+1 ≤ (A:ℝ) ∧ (q+1)/(A:ℝ) ≤ 1/X := by
  have xr : (512:ℝ) ≤ X := by exact_mod_cast hx
  have x : (1:ℝ) ≤ X := by linarith
  have a : 0 < A := lt_of_lt_of_le (pow_pos (by omega) _) lo
  have l : 2*A-1+1 = 2*A := by omega
  have x2 : (X:ℝ)^2 ≤ A := by exact_mod_cast lo
  obtain ⟨_,ha,hb,_⟩ := start X n q xr (by exact_mod_cast hn) (by exact_mod_cast hn') hq
  refine ⟨a,l,?_,hb.trans (pow_le_pow_right₀ (by linarith) (Nat.cast_le.mp (ha.trans x2))),
    hd.trans ((le_self_pow₀ x (by decide : 2 ≠ 0)).trans x2),?_⟩
  · have hl : ((2*A-1:ℕ):ℝ)+1 = 2*(A:ℝ) := by exact_mod_cast l
    rw [Nat.cast_mul,show (X:ℝ)^12 = (X:ℝ)*((X:ℝ)*X^10) by ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hl,show (A:ℝ) ≤ (X:ℝ)^10 by exact_mod_cast hi,
      mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ X by linarith) (by positivity : 0 ≤ (X:ℝ)^10)]
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr a) (by linarith : (0:ℝ) < X),one_mul]
    exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans (by rwa [← sq])

private theorem join_pack (P f X b c : ℝ) (hp : 0 ≤ P)
    (hb : exp (-2/X) ≤ b) (hc : exp (f-9/X) ≤ c) :
    P * exp (f-11/X) ≤ b * (P * c) := by
  have h : f - 11 / X = -2 / X + (f - 9 / X) := by
    simp only [div_eq_mul_inv]
    linarith
  rw [h, Real.exp_add, mul_left_comm P]
  exact mul_le_mul hb (mul_le_mul_of_nonneg_left hc hp)
    (mul_nonneg hp (Real.exp_pos _).le) ((Real.exp_pos _).le.trans hb)

/-- A first step from length 2A-1 to the standard child window.
The extra gain from a smaller A is kept in f. -/
theorem first_bound (e : Pairing (Port V r)) (X A : ℕ) (lo : X^2 ≤ A) (hi : A ≤ X^10) (q R : ℝ)
    (hx : 512 ≤ X) (hn : X^100 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 2*X^100)
    (hq : 3 ≤ q) (hd : q+1 = (2:ℝ)*r) (hd' : q+1 ≤ X) (hr : 1 ≤ R)
    (Y : ℕ) (hy : 512 ≤ Y) (hxy : 2*Y ≤ X) (hlo : X^7 ≤ Y^10) (hhi : Y^10 ≤ X^8)
    (hr' : R ≤ (X:ℝ)^64) (htail : (Fintype.card V:ℝ)*X ≤ 2^Y)
    (G : ∀ D : Finset V, State {v // v ∉ D} r → Pairing (Port (↥D) r))
    (hG : ∀ D o, Induced e D o (G D o)) :
    let u := R*(1+1/(X:ℝ)^10)/Fintype.card V
    let t := X^80
    let K := Y
    let J := 2*Y^10-1
    let f := (log (Fintype.card V) + log (2*(Y:ℝ)^10) - log ((X:ℝ)^80) - log (2*(A:ℝ)))/2
    packMean e X (2*A-1) * Fintype.card V ≤ Q e u ∨
    packMean e X (2*A-1) * exp (f-11/X) ≤
    (∑ D ∈ (Finset.univ : Finset V).powersetCard t,
      (∑ o : State {v // v ∉ D} r, (2 : ℝ) ^ Nat.card (Closed e D o) *
        packMean (G D o) K J) / Fintype.card (State {v // v ∉ D} r)) /
      Nat.choose (Fintype.card V) t := by
  intro u t K J f
  let L := 2*A-1
  have xr : (512:ℝ) ≤ X := by exact_mod_cast hx
  have x : (1:ℝ) ≤ X := by linarith
  have n : (X:ℝ)^100 ≤ Fintype.card V := by exact_mod_cast hn
  have n' : (Fintype.card V:ℝ) ≤ 2*(X:ℝ)^100 := by exact_mod_cast hn'
  obtain ⟨ha,hl,hf,hqA,hdA,loss⟩ := pack_window X _ A q hx hn hn' hq hd' lo hi
  have hp := (show (0:ℝ) ≤ 1 by norm_num).trans (pack_one e X L (by linarith))
  have xp : (0:ℝ) < X := by linarith
  have yp : (1:ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have np : (0:ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) n
  have rp : 0 < R := by linarith
  have up : 0 ≤ u := by unfold u; positivity
  let D := (Fintype.card V:ℝ)*(2*(Y:ℝ)^10)/(X:ℝ)^80
  let T := ⌊(1-2/(X:ℝ))*D/2⌋₊
  obtain ⟨hdx,hm,_,use⟩ := move X Y _ R xr yp n n' (by exact_mod_cast hhi)
    (by exact_mod_cast hlo) rp hr'
  obtain ⟨low,highT,lg⟩ := rounding X D xr hdx
  have ta : 2*(X:ℝ)^10 ≤ 2*(T:ℝ) := by
    have h₀ : (1-3/(X:ℝ))*D ≤ 2*(T:ℝ)-1+1 := by simpa using low
    have h₁ : 2*(T:ℝ)-1+1 ≤ (1-2/(X:ℝ))*D := by simpa using highT
    simpa using (use _ h₀ h₁).1
  let B := 2*T-1
  have hT : A ≤ T := by
    have hh : (X:ℝ)^10 ≤ T := by linarith only [ta]
    exact hi.trans (by exact_mod_cast hh)
  have hb : B+1 = 2*T := by unfold B; omega
  have bl : (B:ℝ)+1 = 2*(T:ℝ) := by exact_mod_cast hb
  have b : (B:ℝ) ≤ 2*(T:ℝ) := by linarith only [bl]
  obtain ⟨_,bs,ub,sam⟩ := use B (by rw [bl]; exact low) (by rw [bl]; exact highT)
  rcases le_total ((X:ℝ)^6) (stock e univ 0 B q⁻¹) with hs | hs
  · exact Or.inl (high e X L B q u hx hn hn' hq hd hd' hs up ub)
  right
  have hh : 2 ≤ f-3/X := by
    unfold f
    have hlen : log (2*(A:ℝ)) ≤ log (2*(X:ℝ)^10) := by
      apply log_le_log (by positivity)
      gcongr
      exact_mod_cast hi
    linarith only [hm,hlen,(div_le_one xp).mpr (by linarith : (3:ℝ) ≤ X)]
  have hu : f-3/X ≤ log (Fintype.card V) := by
    have ln := log_nonneg ((one_le_pow₀ x (n := 100)).trans n)
    have ly : log ((Y:ℝ)^10) ≤ log ((X:ℝ)^80) :=
      log_le_log (by positivity) ((show (Y:ℝ)^10 ≤ (X:ℝ)^8 by exact_mod_cast hhi).trans
        (pow_le_pow_right₀ x (by decide)))
    have la := log_nonneg (show (1:ℝ) ≤ A by exact_mod_cast ha)
    unfold f
    rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by positivity)]
    linarith only [ly,la,ln,show 0 ≤ 3/(X:ℝ) by positivity]
  have h := PortHarmonic.plain L B (by unfold L; omega)
  have ll : (L:ℝ)+1 = 2*(A:ℝ) := by exact_mod_cast hl
  rw [hl,hb,bl,ll] at h
  have wt : f-3/X ≤ ∑ j ∈ Ico (2*A) (2*T), (1:ℝ)^j / (2 * (j:ℝ)) := by
    apply le_trans _ h
    change log D - 6/X ≤ log (2*(T:ℝ)) at lg
    unfold D at lg
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      show 6/(X:ℝ) = 2*(3/X) by ring] at lg
    unfold f
    linarith only [lg]
  have ky : (K:ℝ) ≤ X := by exact_mod_cast (show Y ≤ X by omega)
  obtain ⟨a,δ,s,he,hall⟩ := tune e X L K B A T q X 1 (f-3/X) hq hd xr n hd'
    hl hb ha hT hs hf bs ky hqA htail hdA (by norm_num) le_rfl hh hu wt
  have jy : (J:ℝ) = 2*(Y:ℝ)^10-1 := by
    have h' : J+1 = 2*Y^10 := by
      have : 0 < Y^10 := pow_pos (by omega) _
      unfold J
      omega
    exact eq_sub_of_add_eq (by exact_mod_cast h')
  have hj : (X:ℝ)^7 ≤ J := by
    rw [jy]
    linarith only [show (X:ℝ)^7 ≤ (Y:ℝ)^10 by exact_mod_cast hlo,one_le_pow₀ yp (n:=10)]
  have sv : exp (-2/X) ≤ survival (Fintype.card V) t X L K J (1/X) := by
    unfold survival t
    rw [Nat.cast_pow]
    exact surviving X _ _ K J xr n hf ky hj
  have ht' : t ≤ Fintype.card V :=
    (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 80 ≤ 100)).trans hn
  have sc : t*(B:ℝ)/Fintype.card V ≤ (1-1/X)*J := by
    unfold t
    rw [Nat.cast_pow,jy]
    exact sam
  refine le_trans ?_ (PortLink.step e X L K B _ _ J t q a δ s hall ht' (1/X)
    (by positivity) ((div_le_one xp).mpr x) sc ((exp_pos _).le.trans sv) G hG)
  refine join_pack _ _ _ _ _ hp sv (le_trans (exp_le_exp.mpr ?_) he)
  rw [show 9/(X:ℝ) = 9*(1/X) by ring,show 5/(X:ℝ) = 5*(1/X) by ring,
    show 3/(X:ℝ) = 3*(1/X) by ring]
  linarith only [loss]

end PortScale
