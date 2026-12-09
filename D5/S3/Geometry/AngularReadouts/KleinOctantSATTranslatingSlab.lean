/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTranslatingSlab
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTranslatingSlab
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five tetrahedra move a triangular boundary through one slab while changing arbitrary positive squared scales. All local squared lengths are rational linear expressions and every cell is nondegenerate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeMetricChain

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTranslatingSlab
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATMetricNeutralBridge
open KleinOctantSATCoordinateClearing
abbrev Pt (K : Type*) := Fin 3 → K
abbrev Tet (K : Type*) := Fin 4 → Pt K

/-- First mix transverse lengths in two orthants. Then cross a triangular prism
in the third orthant; its far face becomes the next incoming face. -/
def cell : Fin 5 → Fin 4 → Fin 8 :=
  ![![0,1,2,3],![0,1,2,5],![0,1,4,5],![1,4,5,6],![1,6,5,7]]

def points (x p r s : ℝ) : Fin 8 → Pt ℝ :=
  ![![x,0,0],![x+r,0,0],![x,s*p,0],![x,0,s*p],
    ![x,-(s*r),0],![x,0,-(s*r)],![x+r,-(s*r),0],![x+r,0,-(s*r)]]

def spokes (T : Tet ℝ) : Spokes ℝ := fun i => T i.succ - T 0

def lengths {K : Type*} [CommRing K] (a b : K) : Fin 5 → Lengths K :=
  ![rect b a a,rect b a b,KleinOctantSATTetrahedronRational.scale b,
    ![2*b,2*b,b,2*b,b,3*b],![b,2*b,b,3*b,2*b,b]]

theorem realizes (x p r s : ℝ) (hs : s^2=1) (c : Fin 5) :
    squared (spokes (points x p r s ∘ cell c))=lengths (p^2) (r^2) c := by
  funext k
  fin_cases c <;> fin_cases k <;>
    simp [squared,spokes,points,cell,lengths,rect,KleinOctantSATTetrahedronRational.scale,pair,Fin.sum_univ_three] <;>
    ring_nf <;> simp [hs] <;> ring

theorem determinant (x p r s : ℝ) (hs : s^2=1) (c : Fin 5) :
    let v := (Matrix.of (spokes (points x p r s ∘ cell c))).det
    v^2=(![(r*p^2)^2,(r^2*p)^2,(r^3)^2,(r^3)^2,(r^3)^2] : Fin 5 → ℝ) c := by
  fin_cases c <;> simp [Matrix.det_fin_three,spokes,points,cell] <;> ring_nf <;>
    simp [show s^4=1 by rw [show s^4=(s^2)^2 by ring,hs]; norm_num]

theorem nondegenerate (x p r s : ℝ) (hs : s^2=1) (hp : 0<p) (hr : 0<r) (c : Fin 5) :
    (Matrix.of (spokes (points x p r s ∘ cell c))).det≠0 := by
  have eq := determinant x p r s hs c
  intro z
  simp only [z,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at eq
  have nz : 0 < (![r*p^2,r^2*p,r^3,r^3,r^3] : Fin 5 → ℝ) c := by fin_cases c <;> simp <;> positivity
  fin_cases c <;> simp at eq nz <;> nlinarith

def base (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => base r n+r n

def incoming (r : ℕ → ℝ) (n : ℕ) := r (n-1)
def orientation (n : ℕ) := (-1:ℝ)^n
def layer (r : ℕ → ℝ) (n : ℕ) := points (base r n) (incoming r n) (r n) (orientation n)

theorem orientation_sq (n : ℕ) : (orientation n)^2=1 := by rw [orientation,←pow_mul,pow_mul']; norm_num

theorem interface (r : ℕ → ℝ) (n : ℕ) :
    (layer r n 1,layer r n 6,layer r n 7)=(layer r (n+1) 0,layer r (n+1) 2,layer r (n+1) 3) := by
  simp [layer,base,points,incoming,orientation,pow_succ]

theorem rational_metric (a : ℕ → ℚ) (ha : ∀ i, 0<a i) (n : ℕ) (c : Fin 5) (k : Fin 6) :
    squared (spokes (layer (fun i => Real.sqrt (a i:ℝ)) n ∘ cell c)) k =
      (lengths (a (n-1)) (a n) c k:ℝ) := by
  rw [layer,realizes _ _ _ _ (orientation_sq n)]
  simp only [incoming,Real.sq_sqrt (le_of_lt (Rat.cast_pos.mpr (ha _)))]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTranslatingSlab
