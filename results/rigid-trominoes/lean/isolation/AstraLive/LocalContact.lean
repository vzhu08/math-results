import AstraLive.LocalInterval
noncomputable section
namespace LocalPose
open Filter Topology


variable {d : ℕ → ℝ} {w w' : ℕ → V} {z z' : V} {p q : Cell}

lemma contact (hd : ∀ n, 0 < d n) (ht : Tendsto d atTop (𝓝 0))
    (hw : Tendsto w atTop (𝓝 z)) (hw' : Tendsto w' atTop (𝓝 z'))
    (hz : c z = 0) (hz' : c z' = 0)
    (h : ∀ n x y, In (d n • w n) p x y → ¬ In (d n • w' n) q x y)
    (t : ℝ) (hend : t = 0 ∨ t = 1) :
    (q.1 = p.1 + 1 → q.2 = p.2 →
      u z - s z * (p.2 + t) ≤ u z' - s z' * (p.2 + t)) ∧
    (q.2 = p.2 + 1 → q.1 = p.1 →
      v z + s z * (p.1 + t) ≤ v z' + s z' * (p.1 + t)) := by
  constructor
  · intro hx hy
    refine endpoints (fun t => u z - s z * (p.2+t)) (fun t => u z' - s z' * (p.2+t))
      (by fun_prop) (by fun_prop) ?_ t hend
    intro b hb
    by_contra! hgt
    obtain ⟨r,hr,hr'⟩ := exists_between hgt
    let x : ℝ := p.1 + 1
    let y : ℝ := p.2 + b
    obtain ⟨ha,hb₁⟩ := limits ht hw hz x y r 0
    obtain ⟨ha',hb₂⟩ := limits ht hw' hz' x y r 0
    have h1 := upper hd ht ha (by dsimp [y]; linarith only [hr'])
    have h2 := lower hd ht ha' (by dsimp [y]; linarith only [hr])
    obtain ⟨n,⟨⟨e1,e2⟩,⟨e3,e4⟩⟩,⟨f1,f2⟩,⟨f3,f4⟩⟩ :=
      ((h1.and h2).and ((interior ht hb₁ hb).and (interior ht hb₂ hb))).exists
    have hc : (q.1 : ℝ) = (p.1 : ℝ) + 1 := by rw [hx]; simp
    apply h n (x+d n*r) (y+d n*0)
    · unfold In
      rw [sx,sy]
      dsimp only [x,y] at *
      exact ⟨by linarith only [e1],by linarith only [e2],by linarith only [f1],by linarith only [f2]⟩
    · unfold In
      rw [sx,sy,hc,hy]
      dsimp only [x,y] at *
      exact ⟨by linarith only [e3],by linarith only [e4],by linarith only [f3],by linarith only [f4]⟩
  · intro hy hx
    refine endpoints (fun t => v z + s z * (p.1+t)) (fun t => v z' + s z' * (p.1+t))
      (by fun_prop) (by fun_prop) ?_ t hend
    intro b hb
    by_contra! hgt
    obtain ⟨r,hr,hr'⟩ := exists_between hgt
    let x : ℝ := p.1 + b
    let y : ℝ := p.2 + 1
    obtain ⟨ha,hb₁⟩ := limits ht hw hz x y 0 r
    obtain ⟨ha',hb₂⟩ := limits ht hw' hz' x y 0 r
    have h1 := upper hd ht hb₁ (by dsimp [x]; linarith only [hr'])
    have h2 := lower hd ht hb₂ (by dsimp [x]; linarith only [hr])
    obtain ⟨n,⟨⟨e1,e2⟩,⟨e3,e4⟩⟩,⟨f1,f2⟩,⟨f3,f4⟩⟩ :=
      ((h1.and h2).and ((interior ht ha hb).and (interior ht ha' hb))).exists
    have hc : (q.2 : ℝ) = (p.2 : ℝ) + 1 := by rw [hy]; simp
    apply h n (x+d n*0) (y+d n*r)
    · unfold In
      rw [sx,sy]
      dsimp only [x,y] at *
      exact ⟨by linarith only [f1],by linarith only [f2],by linarith only [e1],by linarith only [e2]⟩
    · unfold In
      rw [sx,sy,hc,hx]
      dsimp only [x,y] at *
      exact ⟨by linarith only [f3],by linarith only [f4],by linarith only [e3],by linarith only [e4]⟩

end LocalPose
end
