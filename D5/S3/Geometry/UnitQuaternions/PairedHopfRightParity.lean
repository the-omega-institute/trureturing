/- GID: D5/S3/Geometry/UnitQuaternions/PairedHopfRightParity
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PairedHopfRightParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Common bilateral routing leaves a single right-address parity in the Hopf overlap, with two blind great circles. -/
import D5.S3.Geometry.UnitQuaternions.BilateralRouteMoments
import D5.S3.Geometry.UnitQuaternions.PairedHopfSupport

noncomputable section
namespace D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
open HurwitzEndpointMoment (Address Gate unit sign)
open BilateralRouteMoments (endpoint gateMean)
open PairedHopfSupport (dot)
open HurwitzAxisCovariance (Axis)
open scoped Quaternion

def conjugateBy (q v : ℍ[ℝ]) := q * v * star q
def purePole (n : Axis) : ℍ[ℝ] := ⟨0, n 0, n 1, n 2⟩
def energy (n : Axis) : ℝ := (n 0)^2 + (n 1)^2 + (n 2)^2
def parity (r : Address) : ℝ := sign r.1 * sign r.2.1 * sign r.2.2
def cosine : ℝ := ((180:ℝ)^2 - 19^2)/181^2

/-- Both preparations use the very same bilateral address and the same Hopf pole. -/
def overlap (n : Axis) (g : Gate) : ℝ :=
  let image (s : Bool) := conjugateBy (unit g.1 * endpoint s * star (unit g.2)) (purePole n)
  dot (image true) (image false)

private def relative : ℍ[ℝ] := ⟨180/181,19/181,0,0⟩

private theorem route_relation : endpoint true = endpoint false * relative := by
  ext <;> norm_num [endpoint, relative, smul_eq_mul] <;> ring

private theorem rotate_mul (a b v : ℍ[ℝ]) :
    conjugateBy (a*b) v = conjugateBy a (conjugateBy b v) := by
  simp only [conjugateBy, star_mul, mul_assoc]

private theorem unit_energy (a : Address) : Quaternion.normSq (unit a) = 1 := by
  obtain ⟨x,y,z⟩ := a
  cases x <;> cases y <;> cases z <;> norm_num [Quaternion.normSq_def',unit,sign]

private theorem second_unit : Quaternion.normSq (endpoint false) = 1 := by
  let e : BilateralRouteMoments.Experiment := ⟨1,(false,false,false),0⟩
  exact (BilateralRouteMoments.bilateral_route_moments e).2.2.1

private theorem rotating_norm {a : ℍ[ℝ]} (ha : Quaternion.normSq a = 1) (v : ℍ[ℝ]) :
    Quaternion.normSq (conjugateBy a v) = Quaternion.normSq v := by
  simp [conjugateBy,map_mul,Quaternion.normSq_star,ha]

private theorem polarization (v w : ℍ[ℝ]) :
    dot v w = (Quaternion.normSq v + Quaternion.normSq w - Quaternion.normSq (v-w))/2 := by
  simp [dot,Quaternion.normSq_def']
  ring

private theorem rotating_dot {a : ℍ[ℝ]} (ha : Quaternion.normSq a=1) (v w : ℍ[ℝ]) :
    dot (conjugateBy a v) (conjugateBy a w) = dot v w := by
  have h : conjugateBy a v - conjugateBy a w = conjugateBy a (v-w) := by
    simp [conjugateBy, mul_sub, sub_mul]
  rw [polarization, h, rotating_norm ha, rotating_norm ha, rotating_norm ha, ← polarization]

private theorem rotated_real (a v : ℍ[ℝ]) :
    (conjugateBy a v).re = Quaternion.normSq a * v.re := by
  simp [conjugateBy, Quaternion.normSq_def']
  ring

private theorem relative_dot (v : ℍ[ℝ]) (hv : v.re=0) :
    dot (conjugateBy relative v) v = cosine * Quaternion.normSq v + (1-cosine)*v.imI^2 := by
  simp [dot,conjugateBy,relative,cosine,Quaternion.normSq_def',hv]
  ring

private theorem axis_projection (r : Address) (n : Axis) :
    (conjugateBy (star (unit r)) (purePole n)).imI^2 =
      ((n 1)^2+(n 2)^2)/2 + parity r * (((n 1)^2-(n 2)^2)/2) := by
  obtain ⟨x,y,z⟩ := r
  cases x <;> cases y <;> cases z <;>
    norm_num [conjugateBy,purePole,unit,sign,parity] <;> ring

private theorem overlap_formula (n : Axis) (g : Gate) :
    overlap n g = cosine * energy n + (1-cosine) *
      (((n 1)^2+(n 2)^2)/2 + parity g.2 * (((n 1)^2-(n 2)^2)/2)) := by
  unfold overlap
  simp only [rotate_mul]
  rw [rotating_dot (unit_energy _), route_relation, rotate_mul, rotating_dot second_unit]
  let y := conjugateBy (star (unit g.2)) (purePole n)
  have realZero : y.re=0 := by simp [y,rotated_real,purePole]
  rw [relative_dot _ realZero, axis_projection, rotating_norm (by simpa [Quaternion.normSq_star] using unit_energy g.2)]
  simp [purePole,energy,Quaternion.normSq_def']

private def positiveGate : Gate := ((true,true,true),(true,true,true))
private def negativeGate : Gate := ((true,true,true),(true,true,false))

/-- No address choice separates the readings precisely on the planes y=z and y=−z.
Their intersections with the unit sphere are the two blind great circles. -/
private theorem blind_iff (n : Axis) :
    (∀ g h, overlap n g = overlap n h) ↔ n 1 = n 2 ∨ n 1 = -n 2 := by
  constructor
  · intro equal
    have e := equal positiveGate negativeGate
    rw [overlap_formula, overlap_formula] at e
    norm_num [positiveGate,negativeGate,parity,sign,cosine] at e
    have xy : (n 1)^2=(n 2)^2 := by linarith only [e]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp xy
  · intro h g k
    have hs := sq_eq_sq_iff_eq_or_eq_neg.mpr h
    simp [overlap_formula,hs]

private theorem unbiased (n : Axis) : gateMean (fun l r => overlap n (l,r)) =
    cosine*energy n + (1-cosine)*(((n 1)^2+(n 2)^2)/2) := by
  simp only [overlap_formula,gateMean,HurwitzAxisCovariance.avg,Fintype.sum_bool]
  norm_num [parity,sign]
  ring

/-- The address law applies to arbitrary poles. On unit poles energy equals one. -/
def overlapLaw (n : Axis) (read : Gate → ℝ) : Prop :=
  (∀ g, read g = cosine*energy n + (1-cosine) *
    (((n 1)^2+(n 2)^2)/2 + parity g.2 * (((n 1)^2-(n 2)^2)/2))) ∧
  ((∀ g h, read g = read h) ↔ n 1 = n 2 ∨ n 1 = -n 2) ∧
  gateMean (fun l r => read (l,r)) = cosine*energy n + (1-cosine)*(((n 1)^2+(n 2)^2)/2)

theorem paired_hopf_right_parity (n : Axis) : overlapLaw n (overlap n) :=
  ⟨overlap_formula n, blind_iff n, unbiased n⟩

end D5.S3.Geometry.UnitQuaternions.PairedHopfRightParity
