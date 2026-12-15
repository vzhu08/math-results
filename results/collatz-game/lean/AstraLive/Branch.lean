import AstraLive.Moves

namespace GamePeak

variable {root cap d : ℕ} {b : Bool}

lemma scaled (j t : ℕ) : t ≤ 2^j*t := by
  have h : 0 < 2^j := Nat.pow_pos (by decide)
  exact Nat.le_mul_of_pos_left _ h

theorem two_moves (j t : ℕ) (ht : 0 < t)
    (hr : root ≤ 1+16*t) (p : Verdict false (1+8*t))
    (tr : Tree root cap d b (1+16*(2^j*t))) :
    1+24*t ≤ cap ∧ ∃ k i a, d = k+2 ∧ Tree root cap k a (1+18*(2^i*t)) := by
  have hj := scaled j t
  obtain ⟨_,l,de,first⟩ := tr.next (by omega) (by omega)
  rw [show 1+16*(2^j*t) = 1+8*(2*(2^j*t)) by omega,
      (jump _).1, (jump _).2] at first
  have mid : ∃ i a, Tree root cap l a (1+24*(2^i*t)) := by
    rcases first with ⟨a,q⟩ | ⟨w,a,q⟩
    · exact ⟨j,a,by rwa [show 1+24*(2^j*t) = 1+12*(2*(2^j*t)) by omega]⟩
    · cases j with
      | zero =>
        have h := (loss_children (by omega) p).1
        rw [(jump _).1] at h
        rw [show 1+6*(2*(2^0*t)) = 1+12*t by ring] at w
        exact False.elim (w h)
      | succ j =>
        exact ⟨j,a,by rwa [show 1+24*(2^j*t) = 1+6*(2*(2^(j+1)*t)) by ring]⟩
  obtain ⟨i,a,q⟩ := mid
  have hi := scaled i t
  obtain ⟨lim,k,dk,next⟩ := q.next (by omega) (by omega)
  rw [show 1+24*(2^i*t) = 1+8*(3*(2^i*t)) by omega,
      (jump _).1, (jump _).2] at next
  refine ⟨by omega,k,?_⟩
  rcases next with ⟨v,s⟩ | ⟨_,v,s⟩
  · exact ⟨i+1,v,by omega,by
      rwa [show 1+18*(2^(i+1)*t) = 1+12*(3*(2^i*t)) by ring]⟩
  · exact ⟨i,v,by omega,by
      rwa [show 1+18*(2^i*t) = 1+6*(3*(2^i*t)) by omega]⟩

theorem iterate (r c j : ℕ) (hc : 0 < c)
    (hr : root ≤ 1+16*(8^r*c)) (p : Verdict false (1+8*(8^r*c)))
    (tr : Tree root cap d b (1+16*(2^j*(8^r*c)))) :
    1+24*(9^r*c) ≤ cap ∧ 2*(r+1) ≤ d := by
  induction r generalizing c j d b with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at hr p tr ⊢
    obtain ⟨lim,k,i,a,dd,_⟩ := two_moves j c hc hr p tr
    exact ⟨lim,by omega⟩
  | succ r ih =>
    have ht : 0 < 8^(r+1)*c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
    obtain ⟨_,k,i,a,dd,h⟩ := two_moves j _ ht hr p tr
    have hg : 0 < 8^r*c := Nat.mul_pos (Nat.pow_pos (by decide)) hc
    have nh : root ≤ 1+16*(8^r*(9*c)) := by
      rw [show 1+16*(8^(r+1)*c) = 1+128*(8^r*c) by ring] at hr
      rw [show 1+16*(8^r*(9*c)) = 1+144*(8^r*c) by ring]
      omega
    have np : Verdict false (1+8*(8^r*(9*c))) := by
      rw [show 1+8*(8^(r+1)*c) = 1+32*(2*(8^r*c)) by ring] at p
      rw [show 1+8*(8^r*(9*c)) = 1+36*(2*(8^r*c)) by ring]
      exact common _ (by omega) p
    rw [show 1+18*(2^i*(8^(r+1)*c)) = 1+16*(2^i*(8^r*(9*c))) by ring] at h
    obtain ⟨m,l⟩ := ih (9*c) i (by omega) nh np h
    rw [show 9^(r+1)*c = 9^r*(9*c) by ring]
    exact ⟨m,by omega⟩

end GamePeak
