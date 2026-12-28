import AstraLive.FourPeaks
import AstraLive.Orbit

namespace SpectralGeometry.Spin

theorem recover {n a b c d : ℤ} (hn : 1 < n) (hne : n ≠ 15)
    (ha : IsCoprime a n) (hb : IsCoprime b n) (hc : IsCoprime c n) (hd : IsCoprime d n)
    (pb : b ≡ a [ZMOD 2]) (pc : c ≡ a [ZMOD 2]) (pd : d ≡ a [ZMOD 2])
    (h : ∀ k : ℤ, cs n (a*k) + cs n (b*k) + cs n (c*k) + cs n (d*k) = 0) :
    cs n a = -cs n b ∨ cs n a = -cs n c ∨ cs n a = -cs n d := by
  by_contra! he
  obtain ⟨ab,ac,ad⟩ := he
  have h₁ := h 1
  simp only [mul_one] at h₁
  have bc : cs n b ≠ -cs n c := fun e => ad (by linarith)
  have bd : cs n b ≠ -cs n d := fun e => ac (by linarith)
  have cd : cs n c ≠ -cs n d := fun e => ab (by linarith)
  have ca : cs n c ≠ -cs n a := fun e => ac (by linarith)
  have hab := no_duplicate hn ha hc hd ab ac h
  have hac := no_duplicate hn ha hb hd ac ab (fun k => by linear_combination h k)
  have had := no_duplicate hn ha hb hc ad ab (fun k => by linear_combination h k)
  have hbc := no_duplicate hn hb hd ha bc bd (fun k => by linear_combination h k)
  have hbd := no_duplicate hn hb hc ha bd bc (fun k => by linear_combination h k)
  have hcd := no_duplicate hn hc ha hb cd ca (fun k => by linear_combination h k)
  have flip {i j : ℤ} (h : ¬ same n i j) : ¬ same n j i := fun e => h e.symm
  obtain ⟨hn',hA⟩ := forced hn ha hb hc hd hab hac had hbc hbd hcd pb pc pd h
  have hB := (forced hn hb ha hc hd (flip hab) hbc hbd hac had hcd
    pb.symm (pc.trans pb.symm) (pd.trans pb.symm) (fun k => by linear_combination h k)).2
  have hC := (forced hn hc ha hb hd (flip hac) (flip hbc) hcd hab had hbd
    pc.symm (pb.trans pc.symm) (pd.trans pc.symm) (fun k => by linear_combination h k)).2
  have hD := (forced hn hd ha hb hc (flip had) (flip hbd) (flip hcd) hab hac hbc
    pd.symm (pb.trans pd.symm) (pc.trans pd.symm) (fun k => by linear_combination h k)).2
  let S : Finset ℤ := {a,b,c,d}
  have hS : S.card ≤ 4 := by
    unfold S
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  apply orbit_impossible hn' hne hS (show a ∈ S by simp [S])
  · intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  intro x hx
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · rcases hA with e|e|e
    · exact ⟨b,by simp [S],e⟩
    · exact ⟨c,by simp [S],e⟩
    · exact ⟨d,by simp [S],e⟩
  · rcases hB with e|e|e
    · exact ⟨a,by simp [S],e⟩
    · exact ⟨c,by simp [S],e⟩
    · exact ⟨d,by simp [S],e⟩
  · rcases hC with e|e|e
    · exact ⟨a,by simp [S],e⟩
    · exact ⟨b,by simp [S],e⟩
    · exact ⟨d,by simp [S],e⟩
  · rcases hD with e|e|e
    · exact ⟨a,by simp [S],e⟩
    · exact ⟨b,by simp [S],e⟩
    · exact ⟨c,by simp [S],e⟩

end SpectralGeometry.Spin
