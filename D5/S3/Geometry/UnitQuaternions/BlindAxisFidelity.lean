/- GID: D5/S3/Geometry/UnitQuaternions/BlindAxisFidelity
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/BlindAxisFidelity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The phase quotient of the actual pilot curves recovers squared scalar fidelity in orthonormal frames but can fail for three independent oblique axes. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import D5.S3.LinearAlgebra.Matrix.TransportTableSigns
import Mathlib.Tactic

namespace D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Address unit sign)
open D5.S3.LinearAlgebra.Matrix.TransportTableSigns (Table)
open Matrix
open scoped Quaternion
noncomputable section

abbrev Axis := Fin 3 → ℝ
def vector (q : ℍ[ℝ]) : Axis := ![q.imI,q.imJ,q.imK]
def radius (q : ℍ[ℝ]) (n : Axis) := q.re^2 + (n ⬝ᵥ vector q)^2

/-- The calibrated quartic evaluated at the actual Hamilton product of pilot and signal. -/
def reading (q : ℍ[ℝ]) (n : Axis) (x y : ℝ) : ℝ :=
  let u := ((⟨x,y*n 0,y*n 1,y*n 2⟩ : ℍ[ℝ])*q).re
  8*u^4-6*u^2

/-- The complete pilot traces coincide after a single change of phase origin on this axis. -/
def blindEq (q p : ℍ[ℝ]) (n : Axis) : Prop :=
  ∃ c s : ℝ, c^2+s^2=1 ∧ ∀ x y : ℝ, x^2+y^2=1 →
    reading q n x y = reading p n (c*x-s*y) (s*x+c*y)

private def scan (a b x y : ℝ) := 8*(a*x-b*y)^4-6*(a*x-b*y)^2

private theorem reading_scan (q : ℍ[ℝ]) (n : Axis) (x y : ℝ) :
    reading q n x y=scan q.re (n ⬝ᵥ vector q) x y := by
  simp [reading,scan,vector,dotProduct,Fin.sum_univ_three]
  ring

private theorem turn_scan (a b c s x y : ℝ) :
    scan a b (c*x-s*y) (s*x+c*y)=scan (a*c-b*s) (a*s+b*c) x y := by
  unfold scan
  rw [show a*(c*x-s*y)-b*(s*x+c*y)=(a*c-b*s)*x-(a*s+b*c)*y by ring]

/-- Five rational unit pilots recover the two coordinates of the highest harmonic. -/
private theorem same_radius (a b u v : ℝ)
    (h : ∀ x y : ℝ, x^2+y^2=1 → scan a b x y=scan u v x y) :
    a^2+b^2=u^2+v^2 := by
  have e0 := h 1 0 (by norm_num)
  have e1 := h 0 1 (by norm_num)
  have e2 := h (3/5) (4/5) (by norm_num)
  have e3 := h (3/5) (-4/5) (by norm_num)
  have e4 := h (4/5) (3/5) (by norm_num)
  unfold scan at e0 e1 e2 e3 e4
  let X (x y : ℝ) := x^4-6*x^2*y^2+y^4
  let Y (x y : ℝ) := -4*x*y*(x^2-y^2)
  have ex : X a b=X u v := by
    dsimp [X]; linear_combination (25/128)*e0+(25/72)*e1-(625/2304)*e2-(625/2304)*e3
  have ey : Y a b=Y u v := by
    dsimp [Y]; linear_combination -(25/96)*e0+(25/96)*e1-(625/672)*e2+(625/672)*e4
  have norm (x y : ℝ) : X x y^2+Y x y^2=(x^2+y^2)^4 := by dsimp [X,Y]; ring
  have equal : (a^2+b^2)^4=(u^2+v^2)^4 := by rw [←norm,←norm,ex,ey]
  exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (4:ℕ)≠0)).mp equal

/-- Complete phase equivalence holds on a single axis for arbitrary real quaternion signals. -/
theorem phase_criterion (q p : ℍ[ℝ]) (n : Axis) :
    blindEq q p n ↔ radius q n=radius p n := by
  let a := q.re
  let b := n ⬝ᵥ vector q
  let u := p.re
  let v := n ⬝ᵥ vector p
  constructor
  · rintro ⟨c,s,rot,trace⟩
    have eq := same_radius a b (u*c-v*s) (u*s+v*c) (fun x y hxy => by
      simpa only [reading_scan,turn_scan] using trace x y hxy)
    change a^2+b^2=u^2+v^2
    linear_combination eq+(u^2+v^2)*rot
  · intro he
    change a^2+b^2=u^2+v^2 at he
    by_cases zero : u^2+v^2=0
    · have ha : a=0 := by nlinarith [sq_nonneg b,sq_nonneg a]
      have hb : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
      have hu : u=0 := by nlinarith [sq_nonneg v,sq_nonneg u]
      have hv : v=0 := by nlinarith [sq_nonneg u,sq_nonneg v]
      refine ⟨1,0,by norm_num,?_⟩
      intro x y _
      rw [reading_scan,reading_scan]
      change scan a b x y=scan u v _ _
      simp [ha,hb,hu,hv,scan]
    let c := (u*a+v*b)/(u^2+v^2)
    let s := (u*b-v*a)/(u^2+v^2)
    have rot : c^2+s^2=1 := by
      dsimp [c,s]; field_simp; linear_combination (u^2+v^2)*he
    have re : u*c-v*s=a := by dsimp [c,s]; field_simp; ring
    have im : u*s+v*c=b := by dsimp [c,s]; field_simp; ring
    refine ⟨c,s,rot,?_⟩
    intro x y _
    rw [reading_scan,reading_scan,turn_scan]
    change scan a b x y=scan (u*c-v*s) (u*s+v*c) x y
    rw [re,im]

private theorem frame_sum (q : ℍ[ℝ]) (R : Table) (orth : Rᵀ * R = 1) :
    ∑ i, radius q (R i) = Quaternion.normSq q + 2*q.re^2 := by
  have h : (R *ᵥ vector q) ⬝ᵥ (R *ᵥ vector q) = vector q ⬝ᵥ vector q := by
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, orth, one_mulVec, dotProduct_comm]
  simp [dotProduct,Fin.sum_univ_three,Matrix.mulVec,vector] at h
  simp [Quaternion.normSq_def',radius,vector,dotProduct,Fin.sum_univ_three]
  nlinarith only [h]

/-- An orthonormal frame of either orientation gives the radial sum for every signal.
Signals of equal norm and equal phase-blind scans have equal squared scalar parts. -/
theorem frame_recovery (R : Table) (orth : Rᵀ * R = 1) :
    (∀ q : ℍ[ℝ], ∑ i, radius q (R i)=Quaternion.normSq q+2*q.re^2) ∧
    ∀ q p : ℍ[ℝ], Quaternion.normSq q=Quaternion.normSq p →
      (∀ i, blindEq q p (R i)) → q.re^2=p.re^2 := by
  refine ⟨fun q => frame_sum q R orth,?_⟩
  intro q p eqnorm same
  have sums := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    (phase_criterion q p _).mp (same i)
  rw [frame_sum q R orth,frame_sum p R orth,eqnorm] at sums
  linarith

/-- The three row vectors before normalization. -/
def lines : Table := ![![1,1,-1],![1,-1,1],![3,1,-5]]

/-- The rows after each line is turned into a unit pilot axis. -/
def oblique (i : Fin 3) : Axis := (Real.sqrt ((lines i) ⬝ᵥ (lines i)))⁻¹ • lines i

/-- Hamilton product of native half-units in the indicated order. -/
def native (w : List Address) : ℍ[ℝ] := (w.map unit).prod

private def first : List Address := [(true,true,true)]
private def second : List Address := [(true,false,false),(true,true,false)]

private theorem values :
    native first = ⟨1/2,1/2,1/2,1/2⟩ ∧ native second=⟨0,1,0,0⟩ := by
  constructor <;> ext <;> norm_num [native,first,second,unit,sign]

private theorem oblique_unit (i : Fin 3) : oblique i ⬝ᵥ oblique i=1 := by
  have t3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have t35 := Real.sq_sqrt (by norm_num : (0:ℝ)≤35)
  fin_cases i <;>
    norm_num [oblique,lines,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;>
    field_simp <;> nlinarith only [t3,t35]

private theorem samples (i : Fin 3) :
    radius (native first) (oblique i)=(![1/3,1/3,9/35] : Axis) i ∧
    radius (native second) (oblique i)=(![1/3,1/3,9/35] : Axis) i := by
  have t3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have t35 := Real.sq_sqrt (by norm_num : (0:ℝ)≤35)
  rw [values.1,values.2]
  fin_cases i <;> constructor <;>
    norm_num [radius,vector,oblique,lines,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul] <;>
    field_simp <;> nlinarith only [t3,t35]

/-- Three independent unit lines admit native signals of different fidelity with
identical scans modulo three independent phase choices. Consequently no decoder
of these three phase-quotient readouts recovers fidelity on all native words. -/
theorem native_obstruction :
    (∀ i, oblique i ⬝ᵥ oblique i=1) ∧ Matrix.det (oblique : Table)≠0 ∧
    (∃ w v : List Address, (native w).re^2=1/4 ∧ (native v).re^2=0 ∧
      ∀ i, blindEq (native w) (native v) (oblique i) ∧
        radius (native w) (oblique i)=(![1/3,1/3,9/35] : Axis) i) ∧
    ¬∃ decode : Axis → ℝ, ∀ w : List Address,
      decode (fun i => radius (native w) (oblique i))=(native w).re^2 := by
  refine ⟨oblique_unit,?_,⟨first,second,?_,?_,?_⟩,?_⟩
  · rw [Matrix.det_fin_three (oblique : Table)]
    norm_num [oblique,lines,dotProduct,Fin.sum_univ_three,Pi.smul_apply,smul_eq_mul]
    ring_nf
    positivity
  · rw [values.1]; norm_num
  · rw [values.2]; norm_num
  · intro i
    exact ⟨(phase_criterion _ _ _).mpr ((samples i).1.trans (samples i).2.symm),(samples i).1⟩
  · rintro ⟨decode,h⟩
    have eq : (fun i => radius (native first) (oblique i))=
        (fun i => radius (native second) (oblique i)) :=
      funext fun i => (samples i).1.trans (samples i).2.symm
    have e := (h first).symm.trans ((congrArg decode eq).trans (h second))
    rw [values.1,values.2] at e
    norm_num at e

end
end D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
