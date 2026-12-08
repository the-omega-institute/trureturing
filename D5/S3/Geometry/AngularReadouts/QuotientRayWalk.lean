/- GID: D5/S3/Geometry/AngularReadouts/QuotientRayWalk
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/QuotientRayWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One native corner followed by a maximal run of the first corner can be peeled by a single quotient; the residual mass contracts, and unbalanced central runs double coordinate spread. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal

namespace D5.S3.Geometry.AngularReadouts.QuotientRayWalk
open BlueprintRayAddress CanonicalRayTerminal
set_option autoImplicit false

def extend (n : ℕ) (q : Ray) : Ray := (q.1+n*(q.2.1+q.2.2),q.2.1,q.2.2)
def ones (q : Ray) := (q.1-1)/(q.2.1+q.2.2)
def remainder (q : Ray) : Ray := ((q.1-1)%(q.2.1+q.2.2)+1,q.2.1,q.2.2)

theorem decomposition (q : Ray) (pos : positive q) : extend (ones q) (remainder q)=q := by
  obtain ⟨x,y,z⟩ := q
  obtain ⟨hx,hy,hz⟩ := pos
  have div := Nat.mod_add_div (x-1) (y+z)
  simp only [extend,ones,remainder,Prod.mk.injEq,and_true]
  rw [Nat.mul_comm]
  omega

theorem residual (q : Ray) (pos : positive q) :
    positive (remainder q) ∧ (remainder q).1 ≤ (remainder q).2.1+(remainder q).2.2 := by
  obtain ⟨x,y,z⟩ := q
  change 0<x ∧ 0<y ∧ 0<z at pos
  have bound := Nat.mod_lt (x-1) (show 0<y+z by omega)
  simp [positive,remainder]
  omega

private theorem first (n : ℕ) (q : Ray) (pos : positive q) :
    walk n (extend n q)=some (List.replicate n 1,q) := by
  induction n with
  | zero => simp [walk,extend]
  | succ n ih =>
    have step : extend (n+1) q=lift 1 (extend n q) := by
      simp [extend,lift,mass,Nat.succ_mul]; omega
    have p : positive (extend n q) := ⟨Nat.add_pos_left pos.1 _,pos.2⟩
    rw [step,walk,peel_lift _ _ p]
    have identity (r : Ray) : scale 1 r=r := by simp [scale]
    simp [identity,ih,List.replicate_succ]

theorem ones_walk (q : Ray) (pos : positive q) :
    walk (ones q) q=some (List.replicate (ones q) 1,remainder q) := by
  simpa only [decomposition q pos] using first (ones q) (remainder q) (residual q pos).1

/-- Stop inside the run and recover the exact intermediate integer triple. -/
theorem ones_prefix (q : Ray) (pos : positive q) (k : ℕ) (bound : k≤ones q) :
    walk k q=some (List.replicate k 1,extend (ones q-k) (remainder q)) := by
  let r := remainder q
  have pr := (residual q pos).1
  have mid : positive (extend (ones q-k) r) := ⟨Nat.add_pos_left pr.1 _,pr.2⟩
  have split : extend k (extend (ones q-k) r)=q := by
    calc
      _ = extend (ones q) r := by
        simp only [extend,Prod.mk.injEq,and_true]
        rw [Nat.add_assoc,← Nat.add_mul,Nat.sub_add_cancel bound]
      _ = q := decomposition q pos
  simpa only [split] using first k _ mid

theorem peel_positive (p q : Ray) (d : Fin 4) (h : peel p=some (d,q)) : positive q := by
  obtain ⟨x,y,z⟩ := p
  simp only [peel] at h
  split_ifs at h
  all_goals cases h
  all_goals simp [positive]
  all_goals omega

theorem corner_walk (p q : Ray) (d : Fin 4) (h : peel p=some (d,q)) :
    walk (ones q+1) p=some (d::List.replicate (ones q) 1,remainder q) := by
  simp [walk,h,ones_walk q (peel_positive p q d h)]

theorem corner_mass (p q : Ray) (d : Fin 4) (h : peel p=some (d,q)) (corner : d≠0) :
    mass p=mass q+(q.2.1+q.2.2) := by
  obtain ⟨x,y,z⟩ := p
  simp only [peel] at h
  split_ifs at h
  all_goals cases h
  all_goals first | contradiction | (simp [mass]; omega)

theorem corner_shrinks (p q : Ray) (d : Fin 4) (h : peel p=some (d,q)) (corner : d≠0) :
    3*mass (remainder q) ≤ 2*mass p := by
  have rel := corner_mass p q d h corner
  have pos := peel_positive p q d h
  have endBound := (residual q pos).2
  have mono : (remainder q).1 ≤ q.1 := by
    have back := congrArg Prod.fst (decomposition q pos)
    change (remainder q).1+_ = q.1 at back
    omega
  change (remainder q).1 ≤ q.2.1+q.2.2 at endBound
  rw [rel]
  change 3*((remainder q).1+q.2.1+q.2.2) ≤ 2*(q.1+q.2.1+q.2.2+(q.2.1+q.2.2))
  omega

def spread (p : Ray) :=
  max p.1 (max p.2.1 p.2.2) - min p.1 (min p.2.1 p.2.2)

theorem central_change (p q : Ray) (h : peel p=some (0,q)) :
    mass q=mass p ∧ spread q=2*spread p := by
  obtain ⟨x,y,z⟩ := p
  simp only [peel] at h
  split_ifs at h
  all_goals cases h
  simp [mass,spread]
  omega

theorem spread_le (p : Ray) : spread p≤mass p := by
  simp [spread,mass]
  omega

theorem zero_spread (p : Ray) (pos : positive p) :
    spread p=0 ↔ ProjectiveRayTerminal.balanced p := by
  simp [spread,ProjectiveRayTerminal.balanced,pos.1]
  omega

end D5.S3.Geometry.AngularReadouts.QuotientRayWalk
