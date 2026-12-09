/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSphericalSeams
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSphericalSeams
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Terminal reversal and the side identifications of a spherical octant preserve angular distance, also in the intrinsic metric product with height. The four core vertices have six right angles apiece. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntervalMesh

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSphericalSeams
open KleinOctantBareLinks KleinOctantExactOne
set_option autoImplicit false

abbrev Vector := Fin 3 → ℝ
def dot (x y : Vector) := ∑ i, x i*y i
def PositiveUnit (x : Vector) := (∀ i, 0≤x i) ∧ dot x x=1
noncomputable def angular (x y : Vector) := Real.arccos (dot x y)
noncomputable def productDistance (x y : Vector × ℝ) :=
  Real.sqrt ((angular x.1 y.1)^2+(x.2-y.2)^2)

theorem dot_permute (p : Equiv.Perm (Fin 3)) (x y : Vector) : dot (x ∘ p) (y ∘ p)=dot x y :=
  Equiv.sum_comp p (fun i => x i*y i)

theorem stays_in_octant (p : Equiv.Perm (Fin 3)) {x : Vector} (h : PositiveUnit x) : PositiveUnit (x ∘ p) :=
  ⟨fun i => h.1 (p i),(dot_permute ..).trans h.2⟩

theorem angular_permute (p : Equiv.Perm (Fin 3)) (x y : Vector) : angular (x ∘ p) (y ∘ p)=angular x y :=
  congrArg Real.arccos (dot_permute p x y)

theorem prism_permute (p : Equiv.Perm (Fin 3)) (x y : Vector × ℝ) :
    productDistance (x.1 ∘ p,x.2) (y.1 ∘ p,y.2)=productDistance x y := by
  simp only [productDistance,angular_permute]

def axis (i : Fin 3) : Vector := fun j => if j=i then 1 else 0

theorem axis_mem (i : Fin 3) : PositiveUnit (axis i) := by
  refine ⟨fun j => by simp [axis]; positivity,?_⟩
  simp [dot,axis]

theorem lid_reverse (i : Fin 3) : axis i ∘ Equiv.swap (0 : Fin 3) 2=axis ((Equiv.swap 0 2) i) := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

theorem edge_angle {i j : Fin 3} (ne : i≠j) : angular (axis i) (axis j)=Real.pi/2 := by
  simp [angular,dot,axis,Ne.symm ne]

def cornersAt (v : Site) :=
  (Finset.univ.filter (fun z : Bool × Site × Fin 3 => corners z.1 z.2.1 z.2.2=v)).card

theorem cone_data (v : Site) : cornersAt v=6 ∧ 2*Real.pi-(cornersAt v:ℝ)*(Real.pi/2)= -Real.pi := by
  have h : cornersAt v=6 := by revert v; decide +kernel
  exact ⟨h,by rw [h]; push_cast; ring⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSphericalSeams
