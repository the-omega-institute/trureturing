/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliDuality
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPSchlaefliDuality
   mirror-E: none(waiver:hyperideal-length-space-localization)
   anchors: []
   utility: none
   digest: Exact differential cancellation and finite dual secant bounds in co-volume. -/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality

def covol (V theta length : ℝ) := 2*V + theta*length

/-- Exact cancellation of the Schläfli term in the covolume derivative. -/
theorem covol_hasDerivAt (V theta length : ℝ → ℝ) (t dtheta dlength : ℝ)
    (hv : HasDerivAt V (-(length t*dtheta)/2) t)
    (hθ : HasDerivAt theta dtheta t) (hl : HasDerivAt length dlength t) :
    HasDerivAt (fun x => covol (V x) (theta x) (length x)) (theta t*dlength) t := by
  convert (hv.const_mul 2).add (hθ.mul hl) using 1
  · rfl
  · ring

/-- The primal and dual tangent residuals agree with reversed endpoints. -/
theorem reversed_secant_identity (V0 V1 theta0 theta1 length0 length1 : ℝ) :
    covol V1 theta1 length1 - covol V0 theta0 length0 - theta0*(length1-length0)
    = 2*(V1-V0)+length1*(theta1-theta0) := by
  unfold covol
  ring

theorem dual_secant_bounds (V0 V1 theta0 theta1 length0 length1 normSq : ℝ)
    (hlo : V0-V1-length1*(theta1-theta0)/2 ≥ -(256/4394)*normSq)
    (hhi : V0-V1-length1*(theta1-theta0)/2 ≤ -(1/1084)*normSq) :
    normSq/542 ≤ covol V1 theta1 length1-covol V0 theta0 length0-theta0*(length1-length0)
    ∧ covol V1 theta1 length1-covol V0 theta0 length0-theta0*(length1-length0) ≤
      (512/4394)*normSq := by
  rw [reversed_secant_identity]
  constructor <;> linarith

open scoped BigOperators

def dot {I : Type*} (U : Finset I) (x y : I → ℝ) := ∑ i ∈ U, x i * y i

def covolFin {I : Type*} (U : Finset I) (V : ℝ) (theta length : I → ℝ) :=
  2*V + dot U theta length

theorem covolFin_hasDerivAt {I : Type*} (U : Finset I)
    (V : ℝ → ℝ) (theta length : ℝ → I → ℝ) (t : ℝ) (dtheta dlength : I → ℝ)
    (hv : HasDerivAt V (-(dot U (length t) dtheta)/2) t)
    (hθ : ∀ i ∈ U, HasDerivAt (fun x => theta x i) (dtheta i) t)
    (hl : ∀ i ∈ U, HasDerivAt (fun x => length x i) (dlength i) t) :
    HasDerivAt (fun x => covolFin U (V x) (theta x) (length x))
      (dot U (theta t) dlength) t := by
  have h := HasDerivAt.sum (u := U) fun i hi => (hθ i hi).mul (hl i hi)
  convert (hv.const_mul 2).add h using 1
  · funext x
    simp [covolFin, dot, Finset.sum_apply]
  · unfold dot
    rw [Finset.sum_add_distrib]
    have hs : (∑ i ∈ U, dtheta i * length t i) = ∑ i ∈ U, length t i * dtheta i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs]
    ring

theorem reversed_secant_fin {I : Type*} (U : Finset I)
    (V0 V1 : ℝ) (theta0 theta1 length0 length1 : I → ℝ) :
    covolFin U V1 theta1 length1 - covolFin U V0 theta0 length0 -
      dot U theta0 (fun i => length1 i-length0 i)
    = 2*(V1-V0)+dot U length1 (fun i => theta1 i-theta0 i) := by
  unfold covolFin dot
  have h₁ := Finset.sum_congr (s₁ := U) (s₂ := U) rfl
    (fun i _ => mul_sub (theta0 i) (length1 i) (length0 i))
  have h₂ : (∑ i ∈ U, length1 i*(theta1 i-theta0 i)) =
      ∑ i ∈ U, (theta1 i*length1 i-theta0 i*length1 i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h₁,h₂,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  ring

theorem dual_secant_bounds_fin {I : Type*} (U : Finset I)
    (V0 V1 : ℝ) (theta0 theta1 length0 length1 : I → ℝ) (normSq : ℝ)
    (hlo : -(256/4394)*normSq ≤
      V0-V1-dot U length1 (fun i => theta1 i-theta0 i)/2)
    (hhi : V0-V1-dot U length1 (fun i => theta1 i-theta0 i)/2 ≤ -(1/1084)*normSq) :
    let R := covolFin U V1 theta1 length1 - covolFin U V0 theta0 length0 -
      dot U theta0 (fun i => length1 i-length0 i)
    normSq/542 ≤ R ∧ R ≤ (512/4394)*normSq := by
  dsimp only
  rw [reversed_secant_fin]
  constructor <;> linarith

#print axioms dual_secant_bounds_fin
#print axioms covolFin_hasDerivAt
#print axioms reversed_secant_fin
#print axioms covol_hasDerivAt
#print axioms reversed_secant_identity
#print axioms dual_secant_bounds
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSchlaefliDuality
