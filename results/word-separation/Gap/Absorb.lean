module

public import Gap.Relations

@[expose] public section
namespace Gap
variable {V : Type}

theorem transport_corner {P : Rel V → Prop} (cl : Closed P) {e z : Rel V}
    (he : P e) (ee : e*e = e) (hz : Two P z) :
    Two (fun r => r ∈ corner P e) (e*z*e) := by
  intro x y u v h k
  obtain ⟨b, h, by'⟩ := step.mp h
  obtain ⟨a, xa, ab⟩ := step.mp h
  obtain ⟨d, k, dv⟩ := step.mp k
  obtain ⟨c, uc, cd⟩ := step.mp k
  obtain ⟨p,hp,pab,pcd⟩ := hz ab cd
  have em : e*p*e ∈ corner P e :=
    ⟨cl (cl he hp) he,by rw [← mul_assoc,← mul_assoc,ee],by rw [mul_assoc,ee]⟩
  exact ⟨_,em,step.mpr ⟨b,step.mpr ⟨a,xa,pab⟩,by'⟩,step.mpr ⟨d,step.mpr ⟨c,uc,pcd⟩,dv⟩⟩

private theorem keep {t : Rel V} {x y z : V} (xz : t.edge x z) (zz : t.edge z z)
    (zy : t.edge z y) (xy : t.edge x y) {m : ℕ} (hm : 0 < m) : (t^m).edge x y := by
  have h (k : ℕ) : (t^(k+1)).edge x z ∧ (t^(k+1)).edge x y := by
    induction k with
    | zero => simpa using And.intro xz xy
    | succ k ih =>
      rw [pow_succ t (k+1)]
      exact ⟨step.mpr ⟨z,ih.1,zz⟩,step.mpr ⟨z,ih.1,zy⟩⟩
  cases m with
  | zero => omega
  | succ k => exact (h k).2

/-- If every pair of edges of a relation can be realized simultaneously
in a member of P, a positive power of a sandwich is contained in its base.
Use a disjoint union of machines to make the choice uniform. -/
theorem absorb [Finite V] {P : Rel V → Prop} (cl : Closed P) (ne : ∃ r, P r)
    {z : Rel V} (hz : Two P z) :
    ∃ e, P e ∧ e*e = e ∧ ∃ m : ℕ, 0 < m ∧
      (e*z*e)^m * (e*z*e)^m = (e*z*e)^m ∧
      ∀ x y, ((e*z*e)^m).edge x y → e.edge x y := by
  obtain ⟨e,he,ee,pow⟩ := base cl ne
  obtain ⟨m,hm,idm⟩ := stable (e*z*e)
  refine ⟨e,he,ee,m,hm,idm,?_⟩
  intro x y h
  obtain ⟨w,xw,ww,wy⟩ := loop idm h
  have cl' : Closed (fun r => r ∈ corner P e) := corner_closed (P := P) cl e
  have both : Two (fun r => r ∈ corner P e) ((e*z*e)^m) := pairs_power cl' (transport_corner cl he ee hz) hm
  obtain ⟨a,ha,pa,qa⟩ := both xw ww
  obtain ⟨b,hb,pb,qb⟩ := both ww wy
  obtain ⟨i,hi,eq⟩ := pow (a*b) (cl' ha hb)
  rw [← eq]
  exact keep (step.mpr ⟨w,pa,pb⟩) (step.mpr ⟨w,qa,pb⟩)
    (step.mpr ⟨w,qa,qb⟩) (step.mpr ⟨w,pa,qb⟩) hi

/-- Two paths sampled at the same K cuts have a simultaneous repeat. -/
theorem collision {U W : Type} [Fintype U] [Fintype W] {k : ℕ}
    (lt : Fintype.card U * Fintype.card W < k) (p : Fin k → U) (q : Fin k → W) :
    ∃ i j, i < j ∧ p i = p j ∧ q i = q j := by
  obtain ⟨i,j,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x => (p x, q x)) (by simpa using lt)
  obtain ⟨a,b⟩ := Prod.mk.inj e
  rcases lt_or_gt_of_ne h with l | l
  · exact ⟨i,j,l,a,b⟩
  · exact ⟨j,i,l,a.symm,b.symm⟩

end Gap
