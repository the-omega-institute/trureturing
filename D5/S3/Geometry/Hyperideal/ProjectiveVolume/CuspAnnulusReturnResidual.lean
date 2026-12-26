/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CuspAnnulusReturnResidual
   mirror-E: none(waiver:literal-ideal-cusp-return)
   anchors: []
   utility: none
   digest: Actual ideal cusp reflection, signed return and normalized horospherical translation. -/
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.ZeroAngleCuspAnnulus

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual
open ConicalCuspFirstJet ZeroAngleCuspAnnulus
noncomputable section

/-- The positive order is the existing physical pair at tau=1;
the negative order uses its reversed literal mirror pair. -/
def cuspPair (s : ℝ) (p : LorentzPoint) : LorentzPoint :=
  if s=1 then physicalPair 1 p else physicalReflection 1 s (physicalReflection 1 (-s) p)

private theorem cuspPair_eq_mirrors (s : ℝ) (p : LorentzPoint) :
    cuspPair s p = physicalReflection 1 s (physicalReflection 1 (-s) p) := by
  unfold cuspPair
  split
  · next h => subst s; rfl
  · rfl

def idealRay : LorentzPoint := ⟨1,1,0,0⟩

theorem cuspMirror_isometry (s : ℝ) (hs : s^2=1) (p r : LorentzPoint) :
    lor (physicalReflection 1 s p) (physicalReflection 1 s r)=lor p r := by
  unfold physicalReflection lor
  norm_num
  linear_combination (2*(-p.t+p.x+s*p.y+s*p.z)*
    (-r.t+r.x+s*r.y+s*r.z))*hs

theorem cuspMirror_fixes_ray (s : ℝ) : physicalReflection 1 s idealRay = idealRay := by
  simp [physicalReflection,idealRay]

theorem cuspMirror_screen (s : ℝ) (hs : s^2=1) (p : LorentzPoint) :
    q (physicalReflection 1 s p)=q p ∧ u (physicalReflection 1 s p)=2*s*q p-u p ∧
      v (physicalReflection 1 s p)=v p := by
  constructor
  · simp [q,screenCoordinates,physicalReflection]
  constructor
  · simp only [u,q,screenCoordinates,physicalReflection]
    norm_num
    linear_combination (-2*(p.y+p.z))*hs
  · simp [v,axialCoordinates,physicalReflection]

/-- Both choices of alternating reflection order give the exact parabolic
return, including the fixed unnormalized ideal ray. -/
theorem exact_cusp_return (s : ℝ) (hs : s^2=1) (n : ℕ) (p : LorentzPoint) :
    q ((cuspPair s)^[n] p)=q p ∧
    u ((cuspPair s)^[n] p)=u p+4*(n:ℝ)*s*q p ∧
    v ((cuspPair s)^[n] p)=v p ∧
    (cuspPair s)^[n] idealRay=idealRay := by
  have hneg : (-s)^2=1 := by simpa using hs
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨hq,hu,hv,hr⟩ := ih p
    let r := (cuspPair s)^[n] p
    obtain ⟨gq,gu,gv⟩ := cuspMirror_screen (-s) hneg r
    obtain ⟨fq,fu,fv⟩ := cuspMirror_screen s hs (physicalReflection 1 (-s) r)
    have pq : q (cuspPair s r) = q r := by
      rw [cuspPair_eq_mirrors]
      exact fq.trans gq
    have pu : u (cuspPair s r) = u r + 4*s*q r := by
      rw [cuspPair_eq_mirrors,fu,gq,gu]
      ring
    have pv : v (cuspPair s r) = v r := by
      rw [cuspPair_eq_mirrors]
      exact fv.trans gv
    have pray : cuspPair s idealRay = idealRay := by
      rw [cuspPair_eq_mirrors,cuspMirror_fixes_ray,cuspMirror_fixes_ray]
    dsimp only [r] at pq pu pv
    simp only [Function.iterate_succ_apply',pq,pu,pv,hq,hu,hv,hr,pray,
      Nat.cast_succ,true_and,and_true]
    ring

/-- Full normalized horosphere readout and actual intrinsic width count.
No limit or zero-height division is taken. -/
theorem normalized_cusp_translation (s : ℝ) (hs : s^2=1) (n : ℕ)
    (p : LorentzPoint) (h : q p ≠ 0) :
    u ((cuspPair s)^[n] p) / q ((cuspPair s)^[n] p) =
      u p / q p + 4*(n:ℝ)*s ∧
    v ((cuspPair s)^[n] p) / q ((cuspPair s)^[n] p) = v p / q p ∧
    (u ((cuspPair s)^[n] p)-u p) / (2*q p) = 2*(n:ℝ)*s := by
  obtain ⟨hq,hu,hv,_⟩ := exact_cusp_return s hs n p
  rw [hq,hu,hv]
  refine ⟨?_,rfl,?_⟩ <;> field_simp <;> ring

/-- Horosphere tangent pairing at fixed q is Euclidean in the two
screen directions with the exact half factor. -/
theorem null_tangent_pairing (p r : LorentzPoint) (hp : q p = 0) (hr : q r = 0) :
    lor p r=(u p * u r+v p * v r)/2 := by
  simp [q,screenCoordinates] at hp hr
  simp only [lor,u,v,screenCoordinates,axialCoordinates,one_mul]
  linear_combination -p.t * hr - r.x * hp

/-- The actual alternating return is a Lorentz isometry, in either order. -/
private theorem cuspPair_iterate_isometry (s : ℝ) (hs : s^2=1)
    (n : ℕ) (p r : LorentzPoint) :
    lor ((cuspPair s)^[n] p) ((cuspPair s)^[n] r)=lor p r := by
  have hn : (-s)^2=1 := by simpa using hs
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply',cuspPair_eq_mirrors]
    rw [cuspMirror_isometry s hs,cuspMirror_isometry (-s) hn]
    exact ih

/-- The literal signed return stays on the future unit sheet. -/
theorem cusp_return_future_unit (s : ℝ) (hs : s^2=1) (n : ℕ)
    (p : LorentzPoint) (ht : 0<p.t) (hp : lor p p = -1) :
    let r := (cuspPair s)^[n] p
    0<r.t ∧ lor r r = -1 := by
  dsimp only
  let r := (cuspPair s)^[n] p
  have hrr : lor r r = -1 := (cuspPair_iterate_isometry s hs n p p).trans hp
  have hpq : 0<q p := by
    by_contra! hn
    simp only [q,screenCoordinates,one_mul,sub_nonpos] at hn
    have hsq := mul_self_le_mul_self ht.le hn
    unfold lor at hp
    nlinarith only [hp,hsq,sq_nonneg p.y,sq_nonneg p.z]
  have hrq : 0<q r := by
    change 0<q ((cuspPair s)^[n] p)
    rw [(exact_cusp_return s hs n p).1]
    exact hpq
  have hprod : (r.t+r.x)*q r=1+r.y^2+r.z^2 := by
    simp only [q,screenCoordinates,one_mul]
    unfold lor at hrr
    nlinarith only [hrr]
  have hrplus : 0<r.t+r.x :=
    pos_of_mul_pos_right (by rw [mul_comm,hprod]; positivity) hrq.le
  have hrminus : 0<r.t-r.x := by
    simpa [q,screenCoordinates] using hrq
  exact ⟨by linarith,hrr⟩

/-- For a unit-sheet point, the literal signed return has an exact
hyperboloid distance cosine. This converts the screen translation into
the intrinsic ambient metric, not just a normalized strip width. -/
theorem cusp_return_hyperbolic_cosine (s : ℝ) (hs : s^2=1) (n : ℕ)
    (p : LorentzPoint) (hp : lor p p = -1) :
    -lor p ((cuspPair s)^[n] p) = 1+4*(n:ℝ)^2*(q p)^2 := by
  let r := (cuspPair s)^[n] p
  have hrr : lor r r = -1 := (cuspPair_iterate_isometry s hs n p p).trans hp
  obtain ⟨hq,hu,hv,_⟩ := exact_cusp_return s hs n p
  change q r=q p at hq
  change u r=u p+4*(n:ℝ)*s*q p at hu
  change v r=v p at hv
  let d : LorentzPoint := ⟨r.t-p.t,r.x-p.x,r.y-p.y,r.z-p.z⟩
  have hdq : q d=0 := by
    simp only [q,screenCoordinates,one_mul] at hq ⊢
    dsimp [d]
    linarith
  have hdu : u d=4*(n:ℝ)*s*q p := by
    simp only [u,screenCoordinates] at hu ⊢
    dsimp [d]
    linarith
  have hdv : v d=0 := by
    simp only [v,axialCoordinates] at hv ⊢
    dsimp [d]
    linarith
  have hm := null_tangent_pairing d d hdq hdq
  rw [hdu,hdv] at hm
  have he : lor d d=lor r r+lor p p-2*lor p r := by
    simp only [lor,d]
    ring
  rw [he,hrr,hp] at hm
  change -lor p r=1+4*(n:ℝ)^2*(q p)^2
  have hh : (4*(n:ℝ)*s*q p)^2=16*(n:ℝ)^2*(q p)^2 := by
    calc
      _ = 16*(n:ℝ)^2*s^2*(q p)^2 := by ring
      _ = _ := by rw [hs,mul_one]
  rw [← pow_two, hh] at hm
  nlinarith only [hm]

#print axioms cusp_return_future_unit
#print axioms cusp_return_hyperbolic_cosine
#print axioms cuspMirror_isometry
#print axioms cuspMirror_fixes_ray
#print axioms cuspMirror_screen
#print axioms exact_cusp_return
#print axioms normalized_cusp_translation
#print axioms null_tangent_pairing
end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CuspAnnulusReturnResidual
