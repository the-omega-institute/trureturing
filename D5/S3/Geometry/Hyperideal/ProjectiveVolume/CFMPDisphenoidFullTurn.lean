/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPDisphenoidFullTurn
   mirror-E: none(waiver:exact-geometric-certificate)
   anchors: []
   utility: none
   digest: Exact scoped geometric target and determinant certificate. -/
import D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalAngleSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open scoped Classical
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidFullTurn
open D5.S3.Geometry.Hyperideal.OriginalCosineDeterminantInterface
open D5.S3.Geometry.Hyperideal.CFMPAnisotropicAngleCorners
open D5.S3.Geometry.Hyperideal.ActualCornerTransport
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPGlobalAngleSupport

def lowCosh : ℝ := 7/4
def highCosh : ℝ := 3*Real.sqrt 3/4

theorem root_cosh_bounds : 1<lowCosh ∧ lowCosh<2 ∧ 1<highCosh ∧ highCosh<2 := by
  have hs := Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)
  have hp := Real.sqrt_nonneg 3
  unfold lowCosh highCosh
  refine ⟨by norm_num,by norm_num,?_,?_⟩ <;> nlinarith only [hs,hp]

private theorem high_sq : highCosh^2=27/16 := by
  unfold highCosh
  have h := Real.sq_sqrt (show 0≤(3:ℝ) by norm_num)
  nlinarith only [h]

/-- Exact actual cosine at the low-valence opposite pair. -/
theorem low_raw : rawCos lowCosh highCosh highCosh lowCosh highCosh highCosh=1/2 := by
  have h := high_sq
  have hD : D1 lowCosh highCosh highCosh=363/32 := by
    unfold D1 lowCosh
    nlinarith only [h]
  have hD' : D2 lowCosh highCosh highCosh=363/32 := by
    unfold D2 lowCosh
    nlinarith only [h]
  have hN : N lowCosh highCosh highCosh lowCosh highCosh highCosh=363/64 := by
    unfold N lowCosh
    nlinarith only [h]
  unfold rawCos
  rw [hD,hD',hN,Real.sqrt_mul_self (by norm_num : (0:ℝ)≤363/32)]
  norm_num

/-- Exact actual cosine at either high-valence opposite pair. -/
theorem high_raw : rawCos highCosh highCosh lowCosh highCosh highCosh lowCosh=
    Real.sqrt 3/2 := by
  have h := high_sq
  have hD : D1 highCosh highCosh lowCosh=363/32 := by
    unfold D1 lowCosh
    nlinarith only [h]
  have hD' : D2 highCosh lowCosh highCosh=363/32 := by
    unfold D2 lowCosh
    nlinarith only [h]
  have hN : N highCosh highCosh lowCosh highCosh highCosh lowCosh=121*highCosh/16 := by
    unfold N lowCosh
    ring
  unfold rawCos
  rw [hD,hD',hN,Real.sqrt_mul_self (by norm_num : (0:ℝ)≤363/32)]
  unfold highCosh
  ring

theorem high_raw_swap : rawCos highCosh lowCosh highCosh highCosh lowCosh highCosh=
    Real.sqrt 3/2 := by
  rw [rawCos_swap_z]
  exact high_raw

def frame : Fin 6→Fin 6→Fin 6 :=
  ![![0,1,2,3,4,5],![1,2,0,4,5,3],![2,1,0,5,4,3],
    ![3,1,5,0,4,2],![4,5,0,1,2,3],![5,4,0,2,1,3]]

def localRaw (x : Fin 6→ℝ) (j : Fin 6) : ℝ :=
  let y := x ∘ frame j
  rawCos (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)

def lowSlot (k : Fin 3) (j : Fin 6) : Prop :=
    j=k.castAdd 3 ∨ j=k.natAdd 3

def localRoot (k : Fin 3) (j : Fin 6) : ℝ := if lowSlot k j then lowCosh else highCosh

/-- All three opposite-pair orientations of the actual root. -/
theorem local_raw_exact (k : Fin 3) (j : Fin 6) :
    localRaw (localRoot k) j = if lowSlot k j then 1/2 else Real.sqrt 3/2 := by
  fin_cases k <;> fin_cases j <;>
    simp [localRaw,localRoot,lowSlot,frame,low_raw,high_raw,high_raw_swap]

theorem local_root_delta (k : Fin 3) :
    -(gram (localRoot k 0) (localRoot k 1) (localRoot k 2)
      (localRoot k 3) (localRoot k 4) (localRoot k 5)).det=11979/256 := by
  have h := high_sq
  have h4 : highCosh^4=(27/16)^2 := by rw [show highCosh^4=(highCosh^2)^2 by ring,h]
  fin_cases k <;>
    simp [localRoot,lowSlot,gram,lowCosh,Matrix.det_succ_row_zero,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove] <;>
    nlinarith only [h,h4]

/-- Actual arccosine values at every slot of the proper 6/12 pattern. -/
theorem local_angle_exact (k : Fin 3) (j : Fin 6) :
    Real.arccos (localRaw (localRoot k) j)=
      if lowSlot k j then Real.pi/3 else Real.pi/6 := by
  rw [local_raw_exact]
  split
  · rw [←Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  · rw [←Real.cos_pi_div_six]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

section Actual
variable {T : Type*} [Fintype T]

/-- Every cell has a valence-six opposite pair and four valence-twelve
slots, with literal repeated owner slots retained. -/
def DegreePattern (q : Pairing T) : Prop :=
  ∀ t,∃ k : Fin 3,∀ j : Fin 6,
    ownerDegree q (P q (t,j))=if lowSlot k j then 6 else 12

def sharedRoot (q : Pairing T) (e : GlobalEdge q) : ℝ :=
    if ownerDegree q e=6 then lowCosh else highCosh

def literalAngle (q : Pairing T) (o : Occurrence T) : ℝ :=
    Real.arccos (localRaw (fun j=>sharedRoot q (P q (o.1,j))) o.2)

theorem actual_local_root (q : Pairing T) (h : DegreePattern q) (t : T) :
    ∃ k : Fin 3,(fun j=>sharedRoot q (P q (t,j)))=localRoot k := by
  obtain ⟨k,hk⟩ := h t
  refine ⟨k,?_⟩
  funext j
  unfold sharedRoot localRoot
  rw [hk j]
  by_cases hL : lowSlot k j <;> simp [hL]

/-- Ordinary determinant defect is positive in every literal cell. -/
theorem actual_root_genuine (q : Pairing T) (h : DegreePattern q) (t : T) :
    -(gram (sharedRoot q (P q (t,0))) (sharedRoot q (P q (t,1)))
      (sharedRoot q (P q (t,2))) (sharedRoot q (P q (t,3)))
      (sharedRoot q (P q (t,4))) (sharedRoot q (P q (t,5)))).det=11979/256 := by
  obtain ⟨k,hk⟩ := actual_local_root q h t
  have he := congrArg (fun x : Fin 6→ℝ => -(gram (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)).det) hk
  exact he.trans (local_root_delta k)

theorem actual_literal_angle (q : Pairing T) (h : DegreePattern q) (o : Occurrence T) :
    literalAngle q o=2*Real.pi/(ownerDegree q (P q o):ℝ) := by
  obtain ⟨k,hk⟩ := h o.1
  have hroot : (fun j=>sharedRoot q (P q (o.1,j)))=localRoot k := by
    funext j
    unfold sharedRoot localRoot
    rw [hk j]
    by_cases hL : lowSlot k j <;> simp [hL]
  unfold literalAngle
  rw [hroot,local_angle_exact]
  have ho := hk o.2
  change ownerDegree q (P q o)=(if lowSlot k o.2 then 6 else 12) at ho
  rw [ho]
  split <;> norm_num <;> ring

/-- Exact full-turn owner sums on the literal quotient of any
actual finite pairing with the degree pattern. -/
theorem actual_full_turn (q : Pairing T) (h : DegreePattern q) (e : GlobalEdge q) :
    M q (literalAngle q) e=2*Real.pi := by
  classical
  have hp : 0<ownerDegree q e := by
    refine Quotient.inductionOn e ?_
    rintro ⟨t,j⟩
    obtain ⟨k,hk⟩ := h t
    change 0<ownerDegree q (P q (t,j))
    rw [hk j]
    split <;> decide
  unfold M
  have ht (o : Occurrence T) :
      (if P q o=e then literalAngle q o else 0)=
      (if P q o=e then 2*Real.pi/(ownerDegree q e:ℝ) else 0) := by
    split
    next he => rw [actual_literal_angle q h o,he]
    next he => rfl
  simp_rw [ht]
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (ownerDegree q e:ℝ)*(2*Real.pi/(ownerDegree q e:ℝ))=2*Real.pi
  have hn : (ownerDegree q e:ℝ)≠0 := by exact_mod_cast hp.ne'
  field_simp [hn]

end Actual

#print axioms low_raw
#print axioms high_raw
#print axioms local_root_delta
#print axioms local_angle_exact
#print axioms actual_root_genuine
#print axioms actual_full_turn
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPDisphenoidFullTurn
