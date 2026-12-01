import LeanInformationAuditInterface.Contract.Registration
import D5.S3.LinearAlgebra.Matrix.TransportTableSigns
import Reg.Support.SingleDependentReadout

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns
open _root_.D5.S3.LinearAlgebra.Matrix.TransportTableSigns
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit _root_.Matrix

abbrev tableSig := signature Unit (fun _ => Table) (fun _ => Table)
def squareInstrument : Realization tableSig := realize tableSig (fun _ _ A => squaredTable A) (fun e => nomatch e)
/-- A signed-coordinate instrument retains the one-table signs. -/
def signedInstrument : Realization tableSig := realize tableSig (fun _ _ A => A) (fun e => nomatch e)

abbrev signs : Arena where
  signature := tableSig
  Law R := ∀ {A B : Table}, A∈orthogonalGroup (Fin 3) ℝ → B∈orthogonalGroup (Fin 3) ℝ →
    (R.readout () () B=squaredTable A ↔ EndpointSigns A B)

private theorem signed_rejects : ¬ signs.Law signedInstrument := by
  intro h
  have p : (-1 : Table) ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    simp
  have ep : EndpointSigns (1 : Table) (-1) := by
    refine ⟨fun _ => -1,fun _ => 1,fun _ => Or.inr rfl,fun _ => Or.inl rfl,?_⟩
    intro i j
    simp
  have eq := (h (A:=1) (B:=-1) (Submonoid.one_mem _) p).mpr ep
  have e := congrArg (fun A : Table => A 0 0) eq
  change (-1 : Table) 0 0 = ((1 : Table) 0 0)^2 at e
  norm_num at e

private theorem square_varies : ObservationalDependence tableSig squareInstrument := by
  intro _
  refine ⟨(),1,0,?_⟩
  intro h
  have e := congrArg (fun A : Table => A 0 0) h
  change ((1 : Table) 0 0)^2 = ((0 : Table) 0 0)^2 at e
  norm_num at e

abbrev Paths := Fin 2 → Rotation
abbrev Residual := Rotation → Rotation → Fin 2 → Table
abbrev blindSig := signature Paths (fun _ => Paths) (fun _ => Residual)
def mountedInstrument : Realization blindSig :=
  realize blindSig (fun _ direct broken => mountedResidual direct broken) (fun e => nomatch e)

/-- An instrument that measures only the first height reports zero residual at the second. -/
def firstHeight : Realization blindSig := realize blindSig (fun _ direct broken input output n =>
  if n=0 then mountedResidual direct broken input output n else 0) (fun e => nomatch e)

private def turn (c z : ℝ) (circle : c^2+z^2=1) : Rotation := by
  refine ⟨twistBlock c z,mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [twistBlock,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three] <;> nlinarith
  · norm_num [twistBlock,Matrix.det_fin_three]
    nlinarith

def step : Rotation := turn (3/5) (4/5) (by norm_num)
private def reverseStep : Rotation := turn (3/5) (-4/5) (by norm_num)

private theorem step_reverse : step⁻¹=reverseStep := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change twistBlock (3/5) (4/5) * twistBlock (3/5) (-4/5) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [twistBlock,Matrix.mul_apply,Fin.sum_univ_three]

private def mid : Paths := ![1,turn (7/25) (24/25) (by norm_num)]
def directTest : Paths := fun n => mid n*step⁻¹
def brokenTest : Paths := fun n => mid n*step

theorem twistTest (n : Fin 2) : ((directTest n)⁻¹*brokenTest n)^2≠1 := by
  have reduce : (directTest n)⁻¹*brokenTest n=step*step := by unfold directTest brokenTest;group
  rw [reduce]
  intro h
  have e := congrArg (fun A : Rotation => (A:Table) 1 2) h
  change (((twistBlock (3/5) (4/5)*twistBlock (3/5) (4/5))^2 : Table) 1 2)=(1:Table) 1 2 at e
  norm_num [twistBlock,Matrix.mul_apply,Fin.sum_univ_three,pow_two] at e

private theorem relativeTest : (mid 0)⁻¹*mid 1=turn (7/25) (24/25) (by norm_num) := by simp [mid]

private theorem acuteTest (v : Fin 3 → ℝ) (t : v 0=0) (u : v ⬝ᵥ v=1) :
    0<v ⬝ᵥ ((↑((mid 0)⁻¹*mid 1):Table) *ᵥ v) := by
  rw [relativeTest]
  change 0<v ⬝ᵥ ((twistBlock (7/25) (24/25)) *ᵥ v)
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_three,twistBlock,t] at u ⊢
  nlinarith

private theorem first_yes : ∃ f g : Rotation, firstHeight.readout () directTest brokenTest f g=0 := by
  refine ⟨1,1,?_⟩
  funext n
  change (if n=0 then mountedResidual directTest brokenTest 1 1 n else 0)=0
  split_ifs with zero
  · subst n
    unfold mountedResidual
    simp only [mounted,inv_one,one_mul,mul_one,directTest,brokenTest,step_reverse]
    apply sub_eq_zero.mpr
    change squaredTable ((1:Table)*twistBlock (3/5) (4/5)) =
      squaredTable ((1:Table)*twistBlock (3/5) (-4/5))
    simp only [one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [squaredTable,twistBlock]
  · rfl

abbrev joint : Arena where
  signature := blindSig
  Law R := ∀ (direct broken midpoint half : Fin 2 → Rotation)
    (c z : Fin 2 → ℝ)
    (_twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (_factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (_factorB : ∀ n, broken n=midpoint n*half n)
    (_block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (s x y w : ℝ)
    (_nonvanishing : ∀ v : Fin 3 → ℝ, v 0=0 → v ⬝ᵥ v=1 →
      v ⬝ᵥ ((↑((midpoint 0)⁻¹*midpoint 1):Table) *ᵥ v)≠0)
    (_r11 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 1=1-2*(x^2+w^2))
    (_r12 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 2=2*(y*w-s*x))
    (_r21 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 1=2*(y*w+s*x))
    (_r22 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 2=1-2*(x^2+y^2)),
    (∃ input output : Rotation, R.readout () direct broken input output=0) ↔ |2*s*x|≤y^2+w^2

private theorem fixture_fails (R : Realization blindSig) (law : joint.Law R) :
    ¬∃ f g : Rotation, R.readout () directTest brokenTest f g=0 := by
  intro h
  have r := (law directTest brokenTest mid (fun _ => step) (fun _ => 3/5) (fun _ => 4/5)
    twistTest (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (4/5) (3/5) 0 0 (fun v t u => (acuteTest v t u).ne')
    (by rw [relativeTest]; norm_num [turn,twistBlock])
    (by rw [relativeTest]; norm_num [turn,twistBlock])
    (by rw [relativeTest]; norm_num [turn,twistBlock])
    (by rw [relativeTest]; norm_num [turn,twistBlock])).mp h
  norm_num at r

private theorem only_one_height_rejected : ¬joint.Law firstHeight := by
  intro h
  exact fixture_fails _ h first_yes

private theorem mounting_varies : ObservationalDependence blindSig mountedInstrument := by
  intro _
  refine ⟨directTest,directTest,brokenTest,?_⟩
  intro eq
  apply fixture_fails mountedInstrument shared_mounting_quaternion_iff
  refine ⟨1,1,?_⟩
  rw [←eq]
  funext n
  exact sub_self _

def signsEvidence : Registration signs (type_of% (@squared_table_iff_endpoint_signs)) where
  actual := squareInstrument
  bridge := Iff.rfl
  variation := ⟨@squared_table_iff_endpoint_signs,signedInstrument,signed_rejects⟩
  sensitivity := sensitivity _ squareInstrument signedInstrument signed_rejects
  dependence := square_varies

def signsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@squared_table_iff_endpoint_signs) (Realization tableSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns.squared_table_iff_endpoint_signs.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns.signsEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨signs⟩
  objectArena := .source ⟨signs⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signs ⟨signsEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tableSig (fun _ _ A => squaredTable A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def jointEvidence : Registration joint (type_of% (@shared_mounting_quaternion_iff)) where
  actual := mountedInstrument
  bridge := Iff.rfl
  variation := ⟨shared_mounting_quaternion_iff,firstHeight,only_one_height_rejected⟩
  sensitivity := sensitivity _ mountedInstrument firstHeight only_one_height_rejected
  dependence := mounting_varies

def jointRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_mounting_quaternion_iff) (Realization blindSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns.shared_mounting_quaternion_iff.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns.jointEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨joint⟩
  objectArena := .source ⟨joint⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source joint ⟨jointEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize blindSig (fun _ direct broken => mountedResidual direct broken) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","arg","body","arg","body","fn","arg","fn","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev allAngles : Arena where
  signature := blindSig
  Law R := ∀ (direct broken midpoint half : Fin 2 → Rotation)
    (c z : Fin 2 → ℝ)
    (_twist : ∀ n, ((direct n)⁻¹*broken n)^2≠1)
    (_factorD : ∀ n, direct n=midpoint n*(half n)⁻¹)
    (_factorB : ∀ n, broken n=midpoint n*half n)
    (_block : ∀ n, (half n:Table)=twistBlock (c n) (z n))
    (s x y w : ℝ)
    (_r11 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 1=1-2*(x^2+w^2))
    (_r12 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 1 2=2*(y*w-s*x))
    (_r21 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 1=2*(y*w+s*x))
    (_r22 : (↑((midpoint 0)⁻¹*midpoint 1):Table) 2 2=1-2*(x^2+y^2)),
    (∃ input output : Rotation, R.readout () direct broken input output=0) ↔ |2*s*x|≤y^2+w^2 ∨ (2*s^2≤1 ∧ 2*x^2≤1)


/-- A fixture that locks both mounting adjustments at the identity. -/
def fixedMount : Realization blindSig := realize blindSig (fun _ direct broken _ _ =>
  mountedResidual direct broken 1 1) (fun e => nomatch e)

private def mixedMatrix : Table := !![7/9,4/9,4/9;4/9,1/9,-8/9;-4/9,8/9,-1/9]

private def mixedRotation : Rotation := by
  refine ⟨mixedMatrix,mem_specialOrthogonalGroup_iff.mpr ⟨?_,?_⟩⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [mixedMatrix,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  · norm_num [mixedMatrix,Matrix.det_fin_three]

private def mixedMid : Paths := ![1,mixedRotation]
private def mixedDirect : Paths := fun n => mixedMid n*step⁻¹
private def mixedBroken : Paths := fun n => mixedMid n*step

private theorem mixedTwist (n : Fin 2) : ((mixedDirect n)⁻¹*mixedBroken n)^2≠1 := by
  have eq : (mixedDirect n)⁻¹*mixedBroken n=(directTest n)⁻¹*brokenTest n := by
    unfold mixedDirect mixedBroken directTest brokenTest
    group
  rw [eq]
  exact twistTest n

private theorem fixed_rejects : ¬allAngles.Law fixedMount := by
  intro law
  have rel : (mixedMid 0)⁻¹*mixedMid 1=mixedRotation := by simp [mixedMid]
  have test := law mixedDirect mixedBroken mixedMid (fun _ => step) (fun _ => 3/5) (fun _ => 4/5)
    mixedTwist (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (2/3) (2/3) (1/3) 0
    (by rw [rel]; norm_num [mixedRotation,mixedMatrix])
    (by rw [rel]; norm_num [mixedRotation,mixedMatrix]) (by rw [rel]; norm_num [mixedRotation,mixedMatrix])
    (by rw [rel]; norm_num [mixedRotation,mixedMatrix])
  obtain ⟨f,g,h⟩ := test.mpr (Or.inr (by norm_num))
  have e := congrArg (fun series : Fin 2 → Table => series 1 0 1) h
  change mountedResidual mixedDirect mixedBroken 1 1 1 0 1=0 at e
  simp only [mountedResidual,mounted,inv_one,one_mul,mul_one,mixedDirect,mixedBroken,step_reverse] at e
  change ((mixedMatrix*twistBlock (3/5) (4/5)) 0 1)^2-((mixedMatrix*twistBlock (3/5) (-4/5)) 0 1)^2=0 at e
  norm_num [mixedMatrix,twistBlock,Matrix.mul_apply,Fin.sum_univ_three] at e

def allAnglesEvidence : Registration allAngles (type_of% (@shared_mounting_all_angles_iff)) where
  actual := mountedInstrument
  bridge := Iff.rfl
  variation := ⟨shared_mounting_all_angles_iff,fixedMount,fixed_rejects⟩
  sensitivity := sensitivity _ mountedInstrument fixedMount fixed_rejects
  dependence := mounting_varies

def allAnglesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_mounting_all_angles_iff) (Realization blindSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns.shared_mounting_all_angles_iff.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns.allAnglesEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨allAngles⟩
  objectArena := .source ⟨allAngles⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source allAngles ⟨allAnglesEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize blindSig (fun _ direct broken => mountedResidual direct broken) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","body","fn","arg","arg","body","arg","body","fn","arg","fn","fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



abbrev frameSig := signature Unit (fun _ => Rotation) (fun _ => Rotation)

def movingFrame : Realization frameSig :=
  realize frameSig (fun _ _ F => F) (fun e => nomatch e)

def fixedFrame : Realization frameSig :=
  realize frameSig (fun _ _ _ => 1) (fun e => nomatch e)

abbrev completion : Arena where
  signature := frameSig
  Law R := ∀ (u v : Fin 3 → ℝ), u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ v = 0 →
    ∃ F : Rotation, (∀ i, (R.readout () () F : Table) i 0 = u i) ∧
      (∀ i, (F : Table) i 1 = v i)

private theorem fixedFrame_rejected : ¬completion.Law fixedFrame := by
  intro law
  obtain ⟨_, first, _⟩ := law ![0, 1, 0] ![1, 0, 0]
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
    (by norm_num [dotProduct, Fin.sum_univ_three])
  have atOrigin := first 0
  change (1 : Table) 0 0 = (0 : ℝ) at atOrigin
  norm_num at atOrigin

private theorem frame_varies : ObservationalDependence frameSig movingFrame := by
  intro _
  refine ⟨(), 1, step, ?_⟩
  intro equal
  have entry := congrArg (fun F : Rotation => (F : Table) 1 2) equal
  change (1 : Table) 1 2 = (twistBlock (3/5) (4/5)) 1 2 at entry
  norm_num [twistBlock] at entry

def frameEvidence : Registration completion (type_of% (@complete_frame)) where
  actual := movingFrame
  bridge := Iff.rfl
  variation := ⟨complete_frame, fixedFrame, fixedFrame_rejected⟩
  sensitivity := sensitivity _ movingFrame fixedFrame fixedFrame_rejected
  dependence := frame_varies

def frameRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@complete_frame) (Realization frameSig) Unit Unit where
  unitName := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns.complete_frame.audit
  realizationName := `Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns.frameEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨completion⟩
  objectArena := .source ⟨completion⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source completion ⟨frameEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSig (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.LinearAlgebra.Matrix.TransportTableSigns
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","arg","body","fn","arg","body","fn","arg","fn","fn","arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.LinearAlgebra.Matrix.TransportTableSigns
