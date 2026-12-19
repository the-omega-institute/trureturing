/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeReflection
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: The antipodal recovery obstruction and exact reflection of actual physical latitude. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeExactHalf
import D5.S3.Quantum.Recovery.ProjectiveTwist.LatitudeQuotientThreshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection

open RTPhysicalLatitude (F Mat root sourceGram sourceSquaredCompanion calibrated gramTest Positive)
open PhysicalLatitudeExactHalf (comp physical physical_lower comp_positive)
local notation "cc" => starRingEnd ℂ
local notation "phase" => root
local notation "source" => sourceGram
local notation "test" => gramTest

noncomputable section
private theorem phase_unit (i : F) : phase i*cc (phase i)=1 := by
  change RTPhysicalLatitude.mode 1 i * cc (RTPhysicalLatitude.mode 1 i) = 1
  rw [RTPhysicalLatitude.mode_sub_conj, RTPhysicalLatitude.mode_product]

private theorem middle_excludes_quarter (b t : ℝ) (hl : 1/4<b) (hu : b<3/4)
    (hp : physical b t) : 1/4 < t := by
  have h := physical_lower b t (by linarith) (by linarith) hp
  dsimp only at h
  have h1 := (le_max_left _ _).trans h
  have hs : (1-2*b)^2 < 1/4 := by
    have ha : 0 < 1/2-(1-2*b) := by linarith
    have hb : 0 < 1/2+(1-2*b) := by linarith
    nlinarith only [mul_pos ha hb]
  rw [sq_abs] at h1
  linarith

def reflectRow (a : F → ℂ) (i : F) : ℂ := phase i^2*cc (a i)

private theorem reflected_source (b : ℝ) (i j : F) :
    source (1-b) i j * cc (phase i)*phase j = cc (source b i j) := by
  simp only [sourceGram, RTPhysicalLatitude.mode,one_mul,map_add,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  have hi := phase_unit i
  have hj := phase_unit j
  push_cast
  calc
    _ = (b:ℂ)*cc (phase i)*phase j +
        (1-(b:ℂ))*(phase i*cc (phase i))*(phase j*cc (phase j)) := by ring
    _ = _ := by rw [hi,hj]; ring

theorem reflected_comp (a d : F → ℂ) (i j : F) :
    comp (reflectRow a) (reflectRow d) i j =
      (cc (phase i)*phase j)^2*cc (comp a d i j) := by
  simp only [comp,reflectRow,map_add,map_mul,map_pow,starRingEnd_self_apply]
  ring

theorem reflected_calibrated (b t : ℝ) (a d : F → ℂ) (i j : F) :
    calibrated (1-b) t (comp (reflectRow a) (reflectRow d)) i j =
      cc (calibrated b t (comp a d) i j) := by
  simp only [calibrated,sourceSquaredCompanion,reflected_comp,map_sub,map_mul,map_pow,Complex.conj_ofReal]
  have h : source (1-b) i j^2*(cc (phase i)*phase j)^2 =
      cc (source b i j)^2 := by
    rw [←mul_pow,←mul_assoc,reflected_source]
  have hite : cc (if i=j then (1:ℂ) else 0) = (if i=j then 1 else 0) := by
    split <;> simp
  rw [hite]
  simp only [map_ofNat]
  calc
    _ = 2 * (source (1-b) i j^2*(cc (phase i)*phase j)^2) * cc (comp a d i j) -
      (if i=j then 1 else 0) - ((1-t:ℝ):ℂ) := by ring
    _ = _ := by rw [h]; ring

theorem positive_conjugate (A : Mat) (h : Positive A) :
    Positive (fun i j => cc (A i j)) := by
  intro z
  have hh := h (fun i => cc (z i))
  have he : test (fun i j => cc (A i j)) z = cc (test A (fun i => cc (z i))) := by
    simp only [gramTest,map_sum,map_mul,starRingEnd_self_apply]
  rw [he,Complex.conj_re]
  exact hh

theorem physical_reflection (b t : ℝ) : physical b t ↔ physical (1-b) t := by
  have step (s : ℝ) : physical s t → physical (1-s) t := by
    rintro ⟨a,d,hu,hp⟩
    refine ⟨reflectRow a,reflectRow d,?_,?_⟩
    · intro i
      rw [reflected_comp,hu,map_one,mul_one,mul_comm (cc (phase i)),phase_unit,one_pow]
    · have he : calibrated (1-s) t (comp (reflectRow a) (reflectRow d)) =
          fun i j => cc (calibrated s t (comp a d) i j) := by
          funext i j
          exact reflected_calibrated s t a d i j
      rw [he]
      exact positive_conjugate _ hp
  refine ⟨step b,?_⟩
  intro h
  simpa using step (1-b) h

/-- Compose any proven lower shoulder with the native central obstruction.
The hypothesis uses the same physical matrix, not an abstract LP predicate. -/
theorem connect_symmetric_shoulders (l : ℝ)
    (hshoulder : ∀ b t : ℝ, l≤b → b≤1/4 → physical b t → 1/4<t)
    (b t : ℝ) (hl : l≤b) (hu : b≤1-l) (hp : physical b t) : 1/4<t := by
  by_cases h₁ : b≤1/4
  · exact hshoulder b t hl h₁ hp
  by_cases h₂ : b<3/4
  · exact middle_excludes_quarter b t (lt_of_not_ge h₁) h₂ hp
  · exact hshoulder (1-b) t (by linarith) (by linarith) ((physical_reflection b t).mp hp)

/-- The frozen scalar threshold applies to the actual two-spinor chart
through its companion's measured Fourier weights. -/
theorem physical_supplies_scalar (b t : ℝ) (hp : physical b t) :
    ∃ x : F → ℝ, RTLatitude.feasible b (x 0) (x 1) (x 2) (x 3) t := by
  obtain ⟨a,d,hu,hc⟩ := hp
  let x := RTPhysicalLatitude.modeWeight (comp a d)
  obtain ⟨hn,hs,h0,h1,h2,h3⟩ :=
    RTPhysicalLatitude.physical_matrix_supplies_latitude b t (comp a d) (comp_positive a d) hu hc
  change (∀ k, 0 ≤ x k) at hn
  change (∑ k : F, x k) = 1 at hs
  rw [Fin.sum_univ_four] at hs
  refine ⟨x, hn 0, hn 1, hn 2, hn 3, hs, ?_, ?_, ?_, ?_⟩
  · have hm1 : (-1 : F) = 3 := by decide
    have hm2 : (-2 : F) = 2 := by decide
    convert h0 using 1
    simp [RTPhysicalLatitude.physicalMode, RTLatitude.v0, x, hm1, hm2]
    ring
  · convert h1 using 1
    simp [RTPhysicalLatitude.physicalMode, RTLatitude.v1, x]
    ring
  · convert h2 using 1
    simp [RTPhysicalLatitude.physicalMode, RTLatitude.v2, x]
    ring
  · convert h3 using 1
    simp [RTPhysicalLatitude.physicalMode, RTLatitude.v3, x]
    ring

theorem physical_reflected_subquarter (b t : ℝ) (hl : 3/14 ≤ b) (hu : b ≤ 11/14)
    (hp : physical b t) : 1/4 < t := by
  apply connect_symmetric_shoulders (3/14) (b := b) (t := t) ?_ hl (by linarith) hp
  intro q v hq hv hphys
  obtain ⟨x,hx⟩ := physical_supplies_scalar q v hphys
  exact RTLatitude.extended_subquarter q _ _ _ _ v hq hv hx

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection

#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.middle_excludes_quarter
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.physical_reflection
#print axioms D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalLatitudeReflection.connect_symmetric_shoulders
