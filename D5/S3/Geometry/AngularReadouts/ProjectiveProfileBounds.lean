/- GID: D5/S3/Geometry/AngularReadouts/ProjectiveProfileBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectiveProfileBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first diagonal hit and every partial sum for a successful profile fit in one more bit than the initial coordinate sum. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveDepthProfile
import D5.S3.Geometry.AngularReadouts.SingleTerminalSlot

namespace D5.S3.Geometry.AngularReadouts.ProjectiveProfileBounds
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal QuotientRayWalk BinaryRayTrace
open ProjectiveDepthProfile
set_option autoImplicit false

private theorem extend_bound (t : ℕ) (r : Ray) (good : positive r) :
    t+SingleTerminalSlot.potential r ≤ SingleTerminalSlot.potential (extend t r) := by
  induction t with
  | zero => simp [extend]
  | succ t ih =>
    have h : extend (t+1) r = lift 1 (extend t r) := by simp [extend,lift,mass,Nat.succ_mul]; omega
    have pos : positive (extend t r) := ⟨Nat.add_pos_left good.1 _,good.2⟩
    have peelOk : peel (extend (t+1) r)=some (1,extend t r) := by rw [h,peel_lift _ _ pos]; simp [scale]
    have lower := SingleTerminalSlot.decreases _ _ _ peelOk (off_diagonal t r good)
    omega

theorem batch_bound (p r : Ray) (b : Batch) (ok : next p=some (b,r)) :
    b.2+1+SingleTerminalSlot.potential r ≤ SingleTerminalSlot.potential p := by
  unfold next at ok
  split at ok
  · contradiction
  rename_i active
  cases h : peel p with
  | none => simp [h] at ok
  | some pair =>
    obtain ⟨d,q⟩ := pair
    have off : ¬balanced p := by
      rintro ⟨_,ex,ey⟩; apply active; simp [spread,ex,ey]
    have lower := SingleTerminalSlot.decreases p q d h off
    by_cases center : d=0
    · simp [h,center] at ok
      obtain ⟨rfl,rfl⟩ := ok; omega
    · simp [h,center] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have pos := peel_positive p q d h
      have tail := extend_bound (ones q) (remainder q) (residual q pos).1
      rw [decomposition q pos] at tail
      change ones q+1+_ ≤ _; omega

theorem prepare_bound (fuel : ℕ) (p : Ray) (v : Profile) (ok : prepare fuel p=some v) :
    v.firstDepth+SingleTerminalSlot.potential v.ray ≤ SingleTerminalSlot.potential p ∧
    v.batches.length ≤ fuel ∧ balanced v.ray := by
  have stop {v : Profile} (r : Ray) (h : base r=some v) : v=⟨[],0,r⟩ ∧ balanced r := by
    unfold base at h; split at h <;> simp_all
  induction fuel generalizing p v with
  | zero => obtain ⟨rfl,good⟩ := stop _ ok; simp [good]
  | succ f ih =>
    rw [prepare] at ok
    cases h : next p with
    | none => rw [h] at ok; obtain ⟨rfl,good⟩ := stop _ ok; simp [good]
    | some pair =>
      obtain ⟨b,r⟩ := pair
      simp only [h,Option.map_eq_some_iff] at ok
      obtain ⟨q,out,rfl⟩ := ok
      obtain ⟨time,len,good⟩ := ih r q out
      have step := batch_bound _ _ _ h
      exact ⟨by change b.2+1+q.firstDepth+SingleTerminalSlot.potential q.ray ≤ _; omega,Nat.succ_le_succ len,good⟩

theorem hit_width (p : Ray) (v : Profile) (h : profile p=some v) : v.firstDepth.size ≤ (mass p).size+1 := by
  have le := (prepare_bound _ _ _ h).1
  unfold SingleTerminalSlot.potential at le
  apply Nat.size_le.mpr
  rw [pow_succ]
  have bound := Nat.lt_size_self (mass p); omega

end D5.S3.Geometry.AngularReadouts.ProjectiveProfileBounds
