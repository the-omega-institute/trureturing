/- GID: D5/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/CoaxialHurwitzFingerprint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five coaxial quaternion scans recover an equal-norm signal up to sign and conjugation, with a transverse difference for equal native addresses. -/
import D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
open scoped Quaternion
open HurwitzEndpointMoment (Address unit sign)
open BlindAxisFidelity (Axis vector radius)

def squared (v : Axis) : ℝ := v 0^2+v 1^2+v 2^2
def projection (p : ℍ[ℝ]) (v : Axis) : ℝ := v 0*p.imI+v 1*p.imJ+v 2*p.imK

/-- Squared norm of the cross product of the imaginary part of p with the measurement axis. -/
def perpendicular (p : ℍ[ℝ]) (v : Axis) : ℝ :=
  (p.imJ*v 2-p.imK*v 1)^2+(p.imK*v 0-p.imI*v 2)^2+(p.imI*v 1-p.imJ*v 0)^2

/-- Prepare and observe along the same line. Both the quaternion and the line are normalized. -/
def reading (x : ℍ[ℝ] × Axis) : ℝ :=
  let v := x.2
  let y := x.1*(⟨0,v 0,v 1,v 2⟩ : ℍ[ℝ])*star x.1
  projection y v / (Quaternion.normSq x.1 * squared v)

/-- The scalar and axial contributions to the coaxial quadratic readout. -/
def quadratic (p : ℍ[ℝ]) (v : Axis) := p.re^2*squared v+projection p v^2

/-- Expand a normalized coaxial reading in its quadratic numerator and line energy. -/
theorem expansion (p : ℍ[ℝ]) (v : Axis) :
    reading (p,v)=(2*quadratic p v-Quaternion.normSq p*squared v)/(Quaternion.normSq p*squared v) := by
  unfold reading quadratic projection squared
  simp [Quaternion.normSq_def']
  ring

private theorem unit_reading (p : ℍ[ℝ]) (hp : Quaternion.normSq p ≠ 0) (v : Axis)
    (hv : squared v=1) :
    reading (p,v)=1-2*perpendicular p v/Quaternion.normSq p ∧
    reading (p,v)=2*radius p v/Quaternion.normSq p-1 := by
  have id : quadratic p v + perpendicular p v=Quaternion.normSq p*squared v := by
    simp [quadratic,perpendicular,projection,squared,Quaternion.normSq_def'];ring
  have scalar : quadratic p v = radius p v := by
    simp only [quadratic,hv,mul_one,radius,dotProduct,Fin.sum_univ_three,vector,projection]
    rfl
  rw [hv,mul_one] at id
  rw [expansion,hv,mul_one,scalar]
  constructor <;> field_simp
  linarith

/-- The coordinate axes and their pairwise bisectors, represented by nonzero directions. -/
def six : Fin 6 → Axis := ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,0,1],![0,1,1]]

/-- Global sign and time reversal leave the full coaxial response invariant. -/
def equivalent (p q : ℍ[ℝ]) := p=q ∨ p= -q ∨ p=star q ∨ p= -(star q)

private theorem relative (p q : ℍ[ℝ]) (hn : Quaternion.normSq p=Quaternion.normSq q)
    (hp : Quaternion.normSq p ≠ 0)
    (same : ∀ i : Fin 6, i ≠ 0 → reading (p,six i)=reading (q,six i)) :
    equivalent p q := by
  have quad (i : Fin 6) (hi : i ≠ 0) : quadratic p (six i) = quadratic q (six i) := by
    have e := same i hi
    have energy : squared (six i) ≠ 0 := by fin_cases i <;> norm_num [squared,six]
    rw [expansion,expansion,←hn] at e
    field_simp [hp,energy] at e
    linarith
  have eq₁ := quad 1 (by decide)
  have eq₂ := quad 2 (by decide)
  have eq₃ := quad 3 (by decide)
  have eq₄ := quad 4 (by decide)
  have eq₅ := quad 5 (by decide)
  simp [six,quadratic,projection,squared] at eq₁ eq₂ eq₃ eq₄ eq₅
  simp only [Quaternion.normSq_def'] at hn
  let s := p.re^2-q.re^2
  let xx := p.imI^2-q.imI^2
  let yy := p.imJ^2-q.imJ^2
  let zz := p.imK^2-q.imK^2
  let xy := p.imI*p.imJ-q.imI*q.imJ
  let xz := p.imI*p.imK-q.imI*q.imK
  let yz := p.imJ*p.imK-q.imJ*q.imK
  have ht : s+xx+yy+zz=0 := by
    dsimp only [s,xx,yy,zz]
    linarith only [hn]
  have hy : yy= -s := by
    dsimp only [yy,s]
    linarith only [eq₁]
  have hz : zz= -s := by
    dsimp only [zz,s]
    linarith only [eq₂]
  have hx : xx=s := by linarith only [ht,hy,hz]
  have fxy : 2*s+xx+yy+2*xy=0 := by
    dsimp only [s,xx,yy,xy]
    nlinarith only [eq₃]
  have fxz : 2*s+xx+zz+2*xz=0 := by
    dsimp only [s,xx,zz,xz]
    nlinarith only [eq₄]
  have fyz : 2*s+yy+zz+2*yz=0 := by
    dsimp only [s,yy,zz,yz]
    nlinarith only [eq₅]
  have hxy : xy= -s := by linarith only [fxy,hx,hy]
  have hxz : xz= -s := by linarith only [fxz,hx,hz]
  have hyz : yz=0 := by linarith only [fyz,hy,hz]
  have detZero : xx*yy*zz+2*xy*xz*yz-xx*yz^2-yy*xz^2-zz*xy^2=0 := by
    dsimp only [xx,yy,zz,xy,xz,yz]
    ring
  rw [hx,hy,hz,hxy,hxz,hyz] at detZero
  have cube : s^3=0 := by nlinarith only [detZero]
  have hs : s=0 := by
    by_contra h
    exact (pow_ne_zero 3 h) cube
  have ere : p.re^2=q.re^2 := sub_eq_zero.mp hs
  have ii : p.imI^2=q.imI^2 := sub_eq_zero.mp (hx.trans hs)
  have jj : p.imJ^2=q.imJ^2 := sub_eq_zero.mp (hy.trans (by rw [hs,neg_zero]))
  have kk : p.imK^2=q.imK^2 := sub_eq_zero.mp (hz.trans (by rw [hs,neg_zero]))
  have ij : p.imI*p.imJ=q.imI*q.imJ := sub_eq_zero.mp (hxy.trans (by rw [hs,neg_zero]))
  have ik : p.imI*p.imK=q.imI*q.imK := sub_eq_zero.mp (hxz.trans (by rw [hs,neg_zero]))
  have jk : p.imJ*p.imK=q.imJ*q.imK := sub_eq_zero.mp hyz
  have split (a b : ℝ) (h : a^2=b^2) : a=b ∨ a= -b := by
    have z : (a-b)*(a+b)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp z with l|r <;> [left;right] <;> linarith
  have imag : (p.imI=q.imI ∧ p.imJ=q.imJ ∧ p.imK=q.imK) ∨
      (p.imI= -q.imI ∧ p.imJ= -q.imJ ∧ p.imK= -q.imK) := by
    rcases split _ _ ii with isgn|isgn <;> rcases split _ _ jj with jsgn|jsgn <;>
      rcases split _ _ kk with ksgn|ksgn <;> grind
  unfold equivalent
  rcases split _ _ ere with rs|rs <;> rcases imag with ⟨i,j,k⟩|⟨i,j,k⟩
  · exact Or.inl (Quaternion.ext _ _ rs i j k)
  · exact Or.inr (Or.inr (Or.inl (Quaternion.ext _ _ (by simpa using rs) (by simpa using i) (by simpa using j) (by simpa using k))))
  · exact Or.inr (Or.inr (Or.inr (Quaternion.ext _ _ (by simpa using rs) (by simpa using i) (by simpa using j) (by simpa using k))))
  · exact Or.inr (Or.inl (Quaternion.ext _ _ rs i j k))

private theorem same_series (p q : ℍ[ℝ]) (he : equivalent p q) (v : Axis) :
    reading (p,v)=reading (q,v) := by
  rcases he with rfl|rfl|rfl|rfl <;> simp only [expansion] <;>
    simp [quadratic,projection,Quaternion.normSq_def'] <;> ring

/-- Reverse all three imaginary signs of one native address. -/
def opposite (a : Address) : Address := (!a.1,!a.2.1,!a.2.2)

/-- Apply the equal-address native gate to the x-axis rotor at tangent half-angle t. -/
def gate (a : Address) (t : ℝ) : ℍ[ℝ] :=
  HurwitzEndpointMoment.run [(a,a)] ⟨1,t,0,0⟩

private theorem sign_sq (b : Bool) : sign b ^ 2=1 := by cases b <;> norm_num [sign]
private theorem sign_not (b : Bool) : sign (!b)= -sign b := by cases b <;> norm_num [sign]

private def yrot (s t : ℝ) : ℍ[ℝ] := ⟨1,0,s*t,0⟩
private def zrot (s t : ℝ) : ℍ[ℝ] := ⟨1,0,0,s*t⟩

private theorem transverse (a : Address) (t : ℝ) :
    (∃ u v : ℝ, u^2=1 ∧ v^2=1 ∧ gate a t=yrot u t ∧ gate (opposite a) t=zrot v t) ∨
    (∃ u v : ℝ, u^2=1 ∧ v^2=1 ∧ gate a t=zrot u t ∧ gate (opposite a) t=yrot v t) := by
  let x := sign a.1; let y := sign a.2.1; let z := sign a.2.2
  have xx : x^2=1 := sign_sq _
  have yy : y^2=1 := sign_sq _
  have zz : z^2=1 := sign_sq _
  have coords (b : Address) :
      gate b t = ⟨1,0,(sign b.1*sign b.2.1+sign b.2.2)*t/2,
        (sign b.1*sign b.2.2-sign b.2.1)*t/2⟩ := by
    ext <;> simp [gate,HurwitzEndpointMoment.run,unit] <;>
      ring_nf <;> simp [sign_sq] <;> ring
  have plus : z=x*y ∨ z= -(x*y) := by
    have zero : (z-x*y)*(z+x*y)=0 := by nlinarith only [zz,show (x*y)^2=1 by rw [mul_pow,xx,yy];norm_num]
    rcases mul_eq_zero.mp zero with l|r <;> [left;right] <;> linarith
  rw [coords,coords]
  simp only [opposite,sign_not]
  change (∃ u v : ℝ, _ ∧ _ ∧ ((⟨1,0,(x*y+z)*t/2,(x*z-y)*t/2⟩ : ℍ[ℝ])=_) ∧ _) ∨ _
  rcases plus with h|h
  · left
    refine ⟨z,y,zz,yy,?_,?_⟩ <;> ext <;> simp [yrot,zrot,x,y,z] at * <;>
      grind
  · right
    refine ⟨-y,-z,by simpa using yy,by simpa using zz,?_,?_⟩ <;> ext <;>
      simp [yrot,zrot,x,y,z] at * <;> grind

private theorem native_gap (a : Address) (t : ℝ) (v : Axis) (unitAxis : squared v=1) :
    |reading (gate a t,v)-reading (gate (opposite a) t,v)| =
      2*t^2/(1+t^2)*|v 1^2-v 2^2| := by
  have bound : (1:ℝ)+t^2≠0 := by positivity
  have fy (s : ℝ) (ss : s^2=1) :
      reading (yrot s t,v)=(2*(1+t^2*v 1^2)-(1+t^2))/(1+t^2) := by
    rw [expansion,unitAxis,mul_one]
    simp [quadratic,unitAxis,projection,yrot,Quaternion.normSq_def',mul_pow,ss]
    ring
  have fz (s : ℝ) (ss : s^2=1) :
      reading (zrot s t,v)=(2*(1+t^2*v 2^2)-(1+t^2))/(1+t^2) := by
    rw [expansion,unitAxis,mul_one]
    simp [quadratic,unitAxis,projection,zrot,Quaternion.normSq_def',mul_pow,ss]
    ring
  have identity (x y : ℝ) :
      |(2*(1+t^2*x)-(1+t^2))/(1+t^2)-(2*(1+t^2*y)-(1+t^2))/(1+t^2)| =
      2*t^2/(1+t^2)*|x-y| := by
    rw [show (2*(1+t^2*x)-(1+t^2))/(1+t^2)-(2*(1+t^2*y)-(1+t^2))/(1+t^2)=
      2*t^2/(1+t^2)*(x-y) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤2*t^2/(1+t^2))]
  rcases transverse a t with ⟨u,w,hu,hw,h,g⟩|⟨u,w,hu,hw,h,g⟩
  · rw [h,g,fy _ hu,fz _ hw,identity]
  · rw [abs_sub_comm,h,g,fy _ hw,fz _ hu,identity]

/-- The normalized coaxial projection, its complete five-line ambiguity at fixed norm, and the
readout gap for the native equal-address flip. -/
def fingerprintLaw (p : ℍ[ℝ]) (read : ℍ[ℝ] × Axis → ℝ) : Prop :=
  (∀ v : Axis, squared v=1 →
    read (p,v)=1-2*perpendicular p v/Quaternion.normSq p ∧
    read (p,v)=2*radius p v/Quaternion.normSq p-1) ∧
  (∀ q : ℍ[ℝ], Quaternion.normSq p=Quaternion.normSq q →
    ((∀ i : Fin 6, i ≠ 0 → read (p,six i)=read (q,six i)) ↔ equivalent p q) ∧
    (equivalent p q ↔ ∀ v, read (p,v)=read (q,v))) ∧
  (∀ (a : Address) (t : ℝ) (v : Axis), squared v=1 →
    |read (gate a t,v)-read (gate (opposite a) t,v)| =
      2*t^2/(1+t^2)*|v 1^2-v 2^2|)

/-- The same-axis scalar determines a nonzero equal-norm signal from two coordinate axes and three
bisectors exactly up to sign and conjugation. For equal native addresses the two transverse
responses depend on the squared y and z components of the mounted axis. -/
theorem coaxial_fingerprint (p : ℍ[ℝ]) (nonzero : Quaternion.normSq p ≠ 0) :
    fingerprintLaw p reading := by
  refine ⟨unit_reading p nonzero,?_,native_gap⟩
  intro q norm
  have classify := relative p q norm nonzero
  exact ⟨⟨classify,fun eq i _ => same_series p q eq (six i)⟩,
    ⟨same_series p q,fun all => classify (fun i _ => all (six i))⟩⟩

end D5.S3.Geometry.UnitQuaternions.CoaxialHurwitzFingerprint
