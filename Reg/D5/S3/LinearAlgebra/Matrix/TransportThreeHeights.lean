import Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns
import D5.S3.LinearAlgebra.Matrix.TransportThreeHeights

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.LinearAlgebra.Matrix.TransportThreeHeights
open _root_.D5.S3.LinearAlgebra.Matrix.TransportThreeHeights
open _root_.D5.S3.LinearAlgebra.Matrix.TransportTableSigns
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.Matrix
open _root_.Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns (step directTest brokenTest twistTest)

abbrev ThreePaths := Fin 3 → Rotation
abbrev threeSig := signature ThreePaths (fun _ => ThreePaths) (fun _ => Rotation → Rotation → Fin 3 → Table)
def threeReadout : Realization threeSig :=
  realize threeSig (fun _ direct broken => tripleResidual direct broken) (fun e => nomatch e)
/-- A two-height instrument with its third sample port disabled. -/
def twoSamples : Realization threeSig := realize threeSig (fun _ direct broken f g n =>
  if n=2 then 0 else tripleResidual direct broken f g n) (fun e => nomatch e)

/-- Rotation matrix for a unit quaternion with vanishing final coordinate. -/
private def spin (s x y : ℝ) : Table :=
  !![1-2*y^2,2*x*y,2*s*y;2*x*y,1-2*x^2,-2*s*x;-2*s*y,2*s*x,1-2*(x^2+y^2)]

private def qFrame : Rotation := by
  refine ⟨spin (59/63) (2/63) (22/63),mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · norm_num [spin,Matrix.det_fin_three]

private def tripleMid : ThreePaths := ![1,qFrame,qFrame*qFrame]
private def tripleD : ThreePaths := fun n => tripleMid n*step⁻¹
private def tripleB : ThreePaths := fun n => tripleMid n*step

private theorem inverse_matrix (A : Rotation) : (↑(A⁻¹):Table)=(A:Table).transpose := by
  have h := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp A.property).1
  have h' : (A:Table)*(↑(A⁻¹):Table)=1 := congrArg (fun g : Rotation => (g:Table)) (mul_inv_cancel A)
  calc (↑(A⁻¹):Table)=((A:Table).transpose*(A:Table))*(↑(A⁻¹):Table) := by rw [h,one_mul]
       _=(A:Table).transpose := by rw [Matrix.mul_assoc,h',mul_one]

private structure PairData (i j : Fin 3) where
  s : ℝ
  x : ℝ
  y : ℝ
  unit : s^2+x^2+y^2=1
  rayleigh : 0<2*s^2-1
  both : |2*s*x|≤y^2
  normal : x≠0
  map : (↑((tripleMid i)⁻¹*tripleMid j):Table)=spin s x y

set_option maxHeartbeats 900000 in
private theorem pairData (i j : Fin 3) (ne : i≠j) : Nonempty (PairData i j) := by
  have inv (i j : Fin 3) : (↑((tripleMid i)⁻¹*tripleMid j):Table)=(tripleMid i:Table).transpose*(tripleMid j:Table) := by
    change (↑((tripleMid i)⁻¹):Table)*(tripleMid j:Table)=_
    rw [inverse_matrix]
  fin_cases i <;> fin_cases j
  all_goals try exact (ne rfl).elim
  · refine ⟨59/63,2/63,22/63,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    rw [inv]
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [tripleMid,qFrame,spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · refine ⟨2993/3969,236/3969,2596/3969,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    rw [inv]
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [tripleMid,qFrame,spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · refine ⟨59/63,-2/63,-22/63,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    rw [inv]
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [tripleMid,qFrame,spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · refine ⟨59/63,2/63,22/63,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    rw [inv]
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [tripleMid,qFrame,spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · refine ⟨2993/3969,-236/3969,-2596/3969,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    rw [inv]
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [tripleMid,qFrame,spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · refine ⟨59/63,-2/63,-22/63,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
    rw [inv]
    ext k l
    fin_cases k <;> fin_cases l <;> norm_num [tripleMid,qFrame,spin,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]

private theorem triple_twist (n : Fin 3) : ((tripleD n)⁻¹*tripleB n)^2≠1 := by
  have eq : (tripleD n)⁻¹*tripleB n=(directTest 0)⁻¹*brokenTest 0 := by
    unfold tripleD tripleB directTest brokenTest
    group
  rw [eq]
  exact twistTest 0

private theorem triple_acute (i j : Fin 3) (ne : i≠j) (w : Fin 3 → ℝ) (t : w 0=0) (u : w ⬝ᵥ w=1) :
    0<w ⬝ᵥ ((↑((tripleMid i)⁻¹*tripleMid j):Table) *ᵥ w) := by
  obtain ⟨q⟩ := pairData i j ne
  have du : (w 1)^2+(w 2)^2=1 := by simpa [dotProduct,Fin.sum_univ_three,t,pow_two] using u
  rw [q.map]
  have form : w ⬝ᵥ (spin q.s q.x q.y *ᵥ w)=2*q.s^2-1+2*(q.y*w 1)^2 := by
    simp [spin,dotProduct,Matrix.mulVec,Fin.sum_univ_three,t]
    linear_combination (1-2*q.x^2-2*q.y^2)*du - 2*q.unit
  linarith [form,q.rayleigh,sq_nonneg (q.y*w 1)]

private theorem triple_moves (i j : Fin 3) (ne : i≠j) (w : Fin 3 → ℝ) (t : w 0=0) (u : w ⬝ᵥ w=1) :
    (↑((tripleMid i)⁻¹*tripleMid j):Table) *ᵥ w ≠ w := by
  obtain ⟨q⟩ := pairData i j ne
  rw [q.map]
  intro eq
  have e1 := congrFun eq 1
  have e2 := congrFun eq 2
  simp [spin,Matrix.mulVec,dotProduct,Fin.sum_univ_three,t] at e1 e2
  have g1 : 4*q.x^2*w 1=0 := by
    linear_combination (-2*(q.x^2+q.y^2))*e1+2*q.s*q.x*e2-4*q.x^2*(w 1)*q.unit
  have g2 : 4*q.x^2*w 2=0 := by
    linear_combination (-2*q.s*q.x)*e1-2*q.x^2*e2-4*q.x^2*(w 2)*q.unit
  have h : 4*q.x^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ q.normal)
  simp [dotProduct,Fin.sum_univ_three,t,(mul_eq_zero.mp g1).resolve_left h,(mul_eq_zero.mp g2).resolve_left h] at u

private theorem triple_moves_line (i j : Fin 3) (ne : i≠j) (w : Fin 3 → ℝ) (t : w 0=0) (u : w ⬝ᵥ w=1) :
    (↑((tripleMid i)⁻¹*tripleMid j):Table) *ᵥ w≠w ∧
      (↑((tripleMid i)⁻¹*tripleMid j):Table) *ᵥ w≠-w := by
  refine ⟨triple_moves i j ne w t u,?_⟩
  intro eq
  have h:=triple_acute i j ne w t u
  rw [eq,dotProduct_neg,u] at h
  norm_num at h

/-- Every pair of the three proper transports has a working common mounting. -/
private theorem pairwise_blind (i j : Fin 3) (ne : i≠j) :
    ∃ f g : Rotation, tripleResidual tripleD tripleB f g i=0 ∧ tripleResidual tripleD tripleB f g j=0 := by
  obtain ⟨q⟩ := pairData i j ne
  let pick : Fin 2 → Fin 3 := ![i,j]
  let d : Fin 2 → Rotation := fun n => tripleD (pick n)
  let b : Fin 2 → Rotation := fun n => tripleB (pick n)
  let m : Fin 2 → Rotation := fun n => tripleMid (pick n)
  have rel : (↑((m 0)⁻¹*m 1):Table)=spin q.s q.x q.y := q.map
  have ok := shared_mounting_quaternion_iff d b m (fun _ => step) (fun _ => 3/5) (fun _ => 4/5)
    (fun n => triple_twist (pick n)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    q.s q.x q.y 0 (fun v t u => (triple_acute i j ne v t u).ne')
    (by rw [rel];simp [spin]) (by rw [rel];simp [spin];ring)
    (by rw [rel];simp [spin];ring) (by rw [rel];simp [spin])
  obtain ⟨f,g,e⟩ := ok.mpr (by simpa using q.both)
  exact ⟨f,g,congrFun e 0,congrFun e 1⟩

abbrev triple : Arena where
  signature := threeSig
  Law R := ∀ (direct broken midpoint half : Fin 3 → Rotation) (c z : Fin 3 → ℝ)
    (_twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (_factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (_factorB : ∀ n, broken n=midpoint n*half n)
    (_block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (_transverse : ∀ i j, i≠j → ∀ w : Fin 3 → ℝ, w 0=0 → w ⬝ᵥ w=1 →
      w ⬝ᵥ ((↑((midpoint i)⁻¹*midpoint j):Table) *ᵥ w)≠0)
    (_movesLine : ∀ i j, i≠j → ∀ w : Fin 3 → ℝ, w 0=0 → w ⬝ᵥ w=1 →
      (↑((midpoint i)⁻¹*midpoint j):Table) *ᵥ w≠w ∧
      (↑((midpoint i)⁻¹*midpoint j):Table) *ᵥ w≠-w),
    ¬∃ f g : Rotation, R.readout () direct broken f g=0
private theorem two_samples_fail : ¬triple.Law twoSamples := by
  intro law
  apply law tripleD tripleB tripleMid (fun _ => step) (fun _ => 3/5) (fun _ => 4/5)
    triple_twist (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i j ne w t u => (triple_acute i j ne w t u).ne') triple_moves_line
  obtain ⟨f,g,h0,h1⟩ := pairwise_blind 0 1 (by decide)
  refine ⟨f,g,?_⟩
  funext n
  change (if n=2 then 0 else tripleResidual tripleD tripleB f g n)=0
  fin_cases n
  · exact h0
  · exact h1
  · rfl

private theorem three_varies : ObservationalDependence threeSig threeReadout := by
  intro _
  refine ⟨tripleD,tripleD,tripleB,?_⟩
  intro eq
  apply three_height_obstruction tripleD tripleB tripleMid (fun _ => step) (fun _ => 3/5) (fun _ => 4/5)
    triple_twist (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i j ne w t u => (triple_acute i j ne w t u).ne') triple_moves_line
  refine ⟨1,1,?_⟩
  change threeReadout.readout () tripleD tripleB 1 1 = 0
  rw [←eq]
  funext n
  exact sub_self _
def tripleEvidence : Registration triple (type_of% (@three_height_obstruction)) where
  actual := threeReadout
  bridge := Iff.rfl
  variation := ⟨three_height_obstruction,twoSamples,two_samples_fail⟩
  sensitivity := sensitivity _ threeReadout twoSamples two_samples_fail
  dependence := three_varies

def tripleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_height_obstruction) (Realization threeSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.TransportThreeHeights.three_height_obstruction.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.TransportThreeHeights.tripleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨triple⟩
  objectArena := .source ⟨triple⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source triple ⟨tripleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize threeSig (fun _ direct broken => tripleResidual direct broken) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TransportThreeHeights
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","arg","arg","body","arg","body","fn","arg","fn","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.LinearAlgebra.Matrix.TransportThreeHeights
