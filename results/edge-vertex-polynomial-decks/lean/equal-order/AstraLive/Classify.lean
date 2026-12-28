import AstraLive.Even
import AstraLive.Odd
import AstraLive.Spectral
import AstraLive.DeckCoefficients

open Polynomial
noncomputable section
namespace GraphPolynomial

variable {n : ℕ} {A B : Mat n}

lemma split_equal (hp : 0 < n) (ha : Simple A) (hb : Simple B)
    (hd : agree A B) (hs : Split A) : A.charpoly = B.charpoly := by
  obtain ⟨x,hx,h₁,h₂⟩ := split_root ha hb hs hd
  have hc := ((edgeDeckCoefficients n hp).2 A B ha hb hd.1 hd.2).1
  let k := n - (edges A).card
  let t := A.charpoly.coeff k - B.charpoly.coeff k
  have hdiff : A.charpoly - B.charpoly = C t * X ^ k := by
    ext i
    rw [coeff_sub,coeff_C_mul_X_pow]
    by_cases h : i = k
    · subst i
      simp [t]
    · have h' : i + (edges A).card ≠ n := by unfold k at h; omega
      simp [h,hc _ h']
  have he := congrArg (aeval x) hdiff
  rw [map_sub,h₁,h₂,sub_zero,map_mul,map_pow,aeval_X,aeval_C] at he
  have ht : algebraMap ℤ ℝ t = 0 :=
    (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hx.ne')
  have hz : t = 0 := by simpa using ht
  rw [hz,map_zero,zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

lemma equal_order (hp : 0 < n) (ha : Simple A) (hb : Simple B)
    (hm : (edges A).card = n) (hm' : (edges B).card = n)
    (hd : agree A B) : A.charpoly = B.charpoly := by
  by_cases hs : Split A
  · exact split_equal hp ha hb hd hs
  by_cases hs' : Split B
  · exact (split_equal hp hb ha ⟨hd.1.symm,hd.2.symm⟩ hs').symm
  ext k
  by_cases hk : k = 0
  · rw [hk,val_univ,val_univ]
    rcases Nat.even_or_odd n with hn|hn
    · obtain ⟨hc,ht,-⟩ := Peel.stats ha hb hd
      rw [Peel.even_value ha hn hp hm hs, Peel.even_value hb hn hp hm' hs',hc,ht]
    · exact Peel.odd_constant ha hb hn hm hm' hs hs' hd
  exact ((edgeDeckCoefficients n hp).2 A B ha hb hd.1 hd.2).1 k
    (show k + (edges A).card ≠ n by omega)

end GraphPolynomial
