import AstraLive.Rel

namespace SmartGame.Cert

def Correct (t : Task) : Prop :=
  ∀ π, Agrees π t.2.2 → Stuck π t.2.1 t.1

private theorem terminal_sound {p w : Nat} (h : terminal active p w ≠ 0)
    (π : Priority) (n : Nat) : Stuck π p n := by
  unfold terminal at h
  split at h
  next hh =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh
    exact stop_here ((active_zero _).mp hh.1.2) hh.2
  next => contradiction

private theorem unwind (g : Nat → Nat → Nat) {xs : List Nat} {w : Nat}
    (h : xs.foldl (fun z i => if z = 0 then 0 else g z i) w ≠ 0) :
    w ≠ 0 ∧ ∀ i ∈ xs, ∃ z, g z i ≠ 0 := by
  induction xs generalizing w with
  | nil => exact ⟨h,by simp⟩
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := ih (w := if w = 0 then 0 else g w a) h
    have hw : w ≠ 0 := fun e => ha (ite_eq_left e)
    refine ⟨hw, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hm
    · exact ⟨w,by rwa [ite_eq_right hw] at ha⟩
    · exact hl _ hm

private theorem node_sound (next : Nat → Nat → Nat → Nat) (n : Nat)
    (ih : ∀ p R w, next p R w ≠ 0 → Correct (n,p,R))
    (p R w : Nat) (h : node active next p R w ≠ 0) :
    Correct (n+1,p,R) := by
  intro π hr
  unfold node at h
  split at h
  next => exact terminal_sound h π _
  next hne =>
    let xs := indices w
    have hx : xs ≠ [] := by simpa [xs,indices] using hne
    change (if valid (active p) xs (unionRows R xs) then
      xs.foldl (fun z i => if z = 0 then 0 else
        next (after p (pick i)) (extend R i (unionRows R xs)) z)
        (w >>> (4 + (w &&& 15)*7)) else 0) ≠ 0 at h
    split at h
    next hv =>
      obtain ⟨i,hi,hb⟩ := best_member (fun i => π (kind (pick i))) xs hx
      obtain ⟨t,ht⟩ := (unwind (fun z a =>
        next (after p (pick a)) (extend R a (unionRows R xs)) z) h).2 i hi
      exact prepend (chosen_step hr hi hb hv) (ih _ _ _ ht π (agree_more hr hb))
    next => contradiction

theorem run_sound (db : List Task) (ok : ∀ t ∈ db, Correct t)
    (n p R w : Nat) (h : run active db n p R w ≠ 0) : Correct (n,p,R) := by
  induction n generalizing p R w with
  | zero => exact fun π _ => terminal_sound h π _
  | succ n ih =>
    change (if w &&& 15 = 15 then
      if (n+1,p,R) ∈ db then w >>> 4 else 0
      else node active (run active db n) p R w) ≠ 0 at h
    split at h
    · split at h
      next ht => exact ok _ ht
      next => contradiction
    · exact node_sound _ n ih _ _ _ h

/-- Proofs of independent subtrees can be used only at the identical
depth, board and packed priority matrix. -/
structure Certified where
  task : Task
  sound : Correct task

def certify (db : List Certified) (n p R w : Nat)
    (h : run active (db.map Certified.task) n p R w = 1) : Certified where
  task := (n,p,R)
  sound := by
    refine run_sound _ ?_ _ _ _ w (by rw [h]; decide)
    intro t ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ht
    exact c.sound

end SmartGame.Cert
