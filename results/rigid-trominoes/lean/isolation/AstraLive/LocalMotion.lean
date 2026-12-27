import AstraLive.LocalRescale
noncomputable section
namespace LocalPose
open Filter Topology


abbrev V := ℝ × ℝ × ℝ × ℝ
abbrev Cell := ℤ × ℤ
abbrev u (a : V) := a.1
abbrev v (a : V) := a.2.1
abbrev c (a : V) := a.2.2.1
abbrev s (a : V) := a.2.2.2

def X (a : V) (x y : ℝ) := (1+c a)*(x-u a) + s a*(y-v a)
def Y (a : V) (x y : ℝ) := (1+c a)*(y-v a) - s a*(x-u a)
def In (a : V) (p : Cell) (x y : ℝ) :=
  0 < X a x y - p.1 ∧ X a x y - p.1 < 1 ∧ 0 < Y a x y - p.2 ∧ Y a x y - p.2 < 1

def A (x y r t d : ℝ) (a : V) :=
  r-u a + c a*(x+d*(r-u a)) + s a*(y+d*(t-v a))
def B (x y r t d : ℝ) (a : V) :=
  t-v a + c a*(y+d*(t-v a)) - s a*(x+d*(r-u a))

lemma sx (x y r t d : ℝ) (a : V) :
    X (d • a) (x+d*r) (y+d*t) = x + d*A x y r t d a := by
  simp only [X,A,u,v,c,s,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma sy (x y r t d : ℝ) (a : V) :
    Y (d • a) (x+d*r) (y+d*t) = y + d*B x y r t d a := by
  simp only [Y,B,u,v,c,s,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

variable {d : ℕ → ℝ} {w : ℕ → V} {z : V}

lemma tangent (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 z))
    (hc : ∀ n, (1+c (d n • w n))^2 + s (d n • w n)^2 = 1) : c z = 0 := by
  let f : ℝ × V → ℝ := fun p => 2*c p.2 + p.1*((c p.2)^2 + (s p.2)^2)
  have hf : Continuous f := by unfold f c s; fun_prop
  have he : (fun n => f (d n,w n)) = fun _ => 0 := by
    funext n
    apply mul_left_cancel₀ (hd n).ne'
    have h := hc n
    simp only [f,c,s,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h ⊢
    linarith only [h]
  have hlim : Tendsto (fun n => f (d n,w n)) atTop (𝓝 (f (0,z))) :=
    (hf.tendsto _).comp (ht.prodMk_nhds hw)
  rw [he] at hlim
  have h := tendsto_nhds_unique hlim tendsto_const_nhds
  simpa [f] using h

lemma limits (ht : Tendsto d atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 z))
    (hz : c z = 0) (x y r t : ℝ) :
    Tendsto (fun n => A x y r t (d n) (w n)) atTop (𝓝 (r-u z+s z*y)) ∧
    Tendsto (fun n => B x y r t (d n) (w n)) atTop (𝓝 (t-v z-s z*x)) := by
  have hA : Continuous (fun p : ℝ × V => A x y r t p.1 p.2) := by
    unfold A u v c s
    fun_prop
  have hB : Continuous (fun p : ℝ × V => B x y r t p.1 p.2) := by
    unfold B u v c s
    fun_prop
  have ha := (hA.tendsto _).comp (ht.prodMk_nhds hw)
  have hb := (hB.tendsto _).comp (ht.prodMk_nhds hw)
  rw [show r-u z+s z*y = A x y r t 0 z by simp [A,hz],
      show t-v z-s z*x = B x y r t 0 z by simp [B,hz]]
  exact ⟨ha,hb⟩

end LocalPose
end
