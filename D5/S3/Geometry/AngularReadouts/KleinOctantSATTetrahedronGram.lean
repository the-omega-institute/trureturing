/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronGram
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The three elementary symmetric coefficients of the doubled Gram matrix decide realizability of six squared distances in real dimension three, including singular and zero data. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronMetric
import Mathlib.Analysis.Matrix.Order

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronGram
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATCoordinateClearing Matrix
open scoped MatrixOrder
abbrev Mat (K : Type*) := Matrix (Fin 3) (Fin 3) K
variable {K : Type*} [CommRing K]

/-- Twice the Gram matrix, using only additions and subtractions of lengths. -/
def doubled (L : Lengths K) : Mat K :=
  let u := L 0+L 1-L 3
  let v := L 0+L 2-L 4
  let w := L 1+L 2-L 5
  !![2*L 0,u,v; u,2*L 1,w; v,w,2*L 2]

def first (M : Mat K) := M 0 0+M 1 1+M 2 2
def second (M : Mat K) := M 0 0*M 1 1-M 0 1*M 1 0+
  (M 0 0*M 2 2-M 0 2*M 2 0)+(M 1 1*M 2 2-M 1 2*M 2 1)
def third (M : Mat K) :=
  M 0 0*M 1 1*M 2 2 + M 0 1*M 1 2*M 2 0 + M 0 2*M 1 0*M 2 1 -
  M 0 0*M 1 2*M 2 1 - M 0 1*M 1 0*M 2 2 - M 0 2*M 1 1*M 2 0

theorem third_det (M : Mat K) : third M=M.det := by rw [Matrix.det_fin_three]; unfold third; ring

def admissible [LE K] (L : Lengths K) :=
  0 ≤ first (doubled L) ∧ 0 ≤ second (doubled L) ∧ 0 ≤ third (doubled L)

theorem doubled_squared (D : Spokes K) : doubled (squared D)=
    (2:K) • (Matrix.of D * (Matrix.of D).transpose) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubled,squared,pair,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

private theorem injective_real : Function.Injective (doubled (K:=ℝ)) := by
  intro L B h
  have e (i j : Fin 3) := congrArg (fun M : Mat ℝ => M i j) h
  have a := e 0 0
  have b := e 1 1
  have c := e 2 2
  have u := e 0 1
  have v := e 0 2
  have w := e 1 2
  simp [doubled] at a b c u v w
  funext k
  fin_cases k
  · exact a
  · exact b
  · exact c
  · change L 3=B 3
    linarith
  · change L 4=B 4
    linarith
  · change L 5=B 5
    linarith

private theorem cubic (M : Mat ℝ) (t : ℝ) :
    -(M.charpoly.eval (-t))=t^3+first M*t^2+second M*t+third M := by
  rw [Matrix.eval_charpoly,Matrix.det_fin_three]
  simp [Matrix.scalar_apply,Matrix.diagonal,first,second,third]
  ring

private theorem spectral_test (M : Mat ℝ) (h : M.IsHermitian) :
    M.PosSemidef ↔ 0 ≤ first M ∧ 0 ≤ second M ∧ 0 ≤ third M := by
  let l := h.eigenvalues
  have factors (t : ℝ) : (t+l 0)*(t+l 1)*(t+l 2)=t^3+first M*t^2+second M*t+third M := by
    have f := cubic M t
    rw [h.charpoly_eq] at f
    simp only [Fin.prod_univ_three,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at f
    change -((-t-l 0)*(-t-l 1)*(-t-l 2))=_ at f
    linarith only [f,show -((-t-l 0)*(-t-l 1)*(-t-l 2))=(t+l 0)*(t+l 1)*(t+l 2) by ring]
  rw [h.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro nn
    have a : 0 ≤ l 0 := nn 0
    have b : 0 ≤ l 1 := nn 1
    have c : 0 ≤ l 2 := nn 2
    have z := factors 0
    have p := factors 1
    have m := factors (-1)
    refine ⟨?_,?_,?_⟩
    · nlinarith only [a,b,c,p,m,z]
    · nlinarith only [p,m,z,mul_nonneg a b,mul_nonneg a c,mul_nonneg b c]
    · nlinarith only [z,mul_nonneg (mul_nonneg a b) c]
  · rintro ⟨a,b,c⟩ i
    by_contra! neg
    have t : 0 < -l i := neg_pos.mpr neg
    have pos : 0<(-l i)^3+first M*(-l i)^2+second M*(-l i)+third M := by positivity
    have f := factors (-l i)
    rw [←f] at pos
    have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp at pos

theorem real_iff (L : Lengths ℝ) : (∃ D : Spokes ℝ, squared D=L) ↔ admissible L := by
  have herm : (doubled L).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change _ ↔ 0 ≤ first (doubled L) ∧ 0 ≤ second (doubled L) ∧ 0 ≤ third (doubled L)
  rw [←spectral_test _ herm]
  constructor
  · rintro ⟨D,rfl⟩
    rw [doubled_squared]
    exact (Matrix.posSemidef_self_mul_conjTranspose (Matrix.of D)).smul (show (0:ℝ)≤2 by norm_num)
  · intro pos
    have half := pos.smul (show (0:ℝ)≤1/2 by norm_num)
    obtain ⟨A,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp half.nonneg
    refine ⟨fun i j => A j i,injective_real ?_⟩
    rw [doubled_squared]
    change (2:ℝ) • (A.transpose*A)=doubled L
    change (1/2:ℝ) • doubled L=A.transpose*A at eq
    rw [←eq,smul_smul]
    norm_num


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronGram
