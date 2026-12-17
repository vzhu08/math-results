import AstraLive.Defs

/-! Dyadic cells with a free terminal digit. -/
noncomputable section
namespace Plane
variable {m : ℕ}

def pack : (n : ℕ) → (Fin n → Bool) → ℝ → ℝ
  | 0, _, t => t
  | n+1, u, t => (digit (u 0) + pack n (fun i => u i.succ) t) / 2

lemma digit_bounds (b : Bool) : 0 ≤ digit b ∧ digit b ≤ 1 := by
  cases b <;> norm_num [digit]

lemma pack_bounds (u : Fin m → Bool) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ pack m u t ∧ pack m u t ≤ 1 := by
  induction m with
  | zero => exact ht
  | succ m ih =>
    rw [pack]
    constructor <;> linarith [digit_bounds (u 0), ih (fun i => u i.succ)]

def radius (m : ℕ) : ℝ := (1/2 : ℝ)^m / 2

lemma radius_succ (m : ℕ) : radius (m+1) = radius m / 2 := by
  simp only [radius, pow_succ]
  ring

lemma margin (u : Fin m → Bool) :
    radius m ≤ pack m u (1/2) ∧ pack m u (1/2) ≤ 1 - radius m := by
  induction m with
  | zero => norm_num [pack, radius]
  | succ m ih =>
    rw [pack, radius_succ]
    constructor <;> linarith [digit_bounds (u 0), ih (fun i => u i.succ)]

lemma separate (u v : Fin m → Bool) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hd : |pack m u (1/2) - pack m v t| < radius m) : u = v := by
  induction m with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ m ih =>
    rw [pack, pack, radius_succ, abs_lt] at hd
    have h : u 0 = v 0 := by
      have hu := margin (fun i : Fin m => u i.succ)
      have hv := pack_bounds (fun i : Fin m => v i.succ) ht
      cases h₁ : u 0 <;> cases h₂ : v 0 <;> try rfl
      all_goals simp only [h₁,h₂,digit,Bool.false_eq_true,ite_false,ite_true] at hd
      all_goals exfalso; linarith
    rw [h] at hd
    have eq := ih (fun i => u i.succ) (fun i => v i.succ) (by
      rw [abs_lt]; constructor <;> linarith)
    funext i
    exact Fin.cases h (fun j => congrFun eq j) i

lemma encode (m : ℕ) (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) :
    ∃ u : Fin m → Bool, ∃ y : Fin (m+1) → ℝ, y 0 = t ∧
      (0 ≤ y (Fin.last m) ∧ y (Fin.last m) ≤ 1) ∧
      ∀ i : Fin m, 2*y i.castSucc = y i.succ + digit (u i) := by
  induction m generalizing t with
  | zero => exact ⟨Fin.elim0, fun _ => t, rfl, ht, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ : ∃ b : Bool, 0 ≤ 2*t - digit b ∧ 2*t - digit b ≤ 1 := by
      rcases le_total (2*t) 1 with h|h
      · exact ⟨false, by norm_num [digit]; linarith, by norm_num [digit]; linarith⟩
      · exact ⟨true, by norm_num [digit]; linarith, by norm_num [digit]; linarith⟩
    obtain ⟨u,y,h0,h1,hy⟩ := ih _ hb
    refine ⟨Fin.cons b u,Fin.cons t y,by simp,?_,?_⟩
    · rw [← Fin.succ_last,Fin.cons_succ]; exact h1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [h0]
      · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hy j

lemma decode (v : Fin m → Bool) (y : Fin (m+1) → ℝ) {e t : ℝ} (he : 0 < e)
    (ht : |y (Fin.last m) - t| < e)
    (hr : ∀ i : Fin m, |2*y i.castSucc - y i.succ - digit (v i)| < 2*e) :
    |y 0 - pack m v t| < 2*e := by
  induction m with
  | zero => simpa [pack] using lt_trans ht (show e < 2*e by linarith)
  | succ m ih =>
    have h := ih (fun i => v i.succ) (fun i => y i.succ)
      (by simpa only [Fin.succ_last] using ht)
      (fun i => by simpa only [Fin.castSucc_succ] using hr i.succ)
    have h0 := hr 0
    rw [Fin.castSucc_zero] at h0
    rw [pack, abs_lt]
    constructor <;> linarith [abs_lt.mp h, abs_lt.mp h0]

end Plane
