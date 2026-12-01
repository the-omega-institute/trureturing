import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
open _root_.D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit Real

abbrev pairSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ × ℝ)
def pairActual : Realization pairSig := realize pairSig (fun _ _ s => s) (fun x => nomatch x)
def pairErased : Realization pairSig := realize pairSig (fun _ _ _ => (1,0)) (fun x => nomatch x)
private theorem pairDependence : ObservationalDependence pairSig pairActual := by
  intro _
  refine ⟨(),(0,0),(1,0),?_⟩
  intro h
  have := congrArg Prod.fst h
  norm_num [pairActual,realize] at this

abbrev orderArena : Arena where
  signature := pairSig
  Law R := ∀ (s t : ℝ × ℝ), 0<s.1 → 0<t.1 → 0≤s.2 → 0≤t.2 →
    s.1^2+s.2^2=t.1^2+t.2^2 →
    (spinAngle t < spinAngle (R.readout () () s) ↔ s.1-s.2<t.1-t.2)

private theorem orderFails : ¬orderArena.Law pairErased := by
  intro h
  have bogus := (h (3,4) (4,3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)
  have pos : 0 < arctan ((3:ℝ)/4) := arctan_pos.mpr (by norm_num)
  norm_num [spinAngle,pairErased,realize] at bogus
  linarith

abbrev legSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
def legActual : Realization legSig := realize legSig (fun _ _ x => x) (fun x => nomatch x)
def legErased : Realization legSig := realize legSig (fun _ _ _ => 0) (fun x => nomatch x)
private theorem legDependence : ObservationalDependence legSig legActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [legActual,realize]

abbrev spinArena : Arena where
  signature := legSig
  Law R := ∀ (a b c p q : ℝ) (same : Bool), 0<a → 0<b → 0<c → 0<p → 0<q →
    p+q=a+b+c → (p<π/2 ∧ q<π/2 ∧ b<π/2 ∧
      (if same then a<π/2 ∧ c<π/2 else a+c<π/2)) →
    cos (2*p)*cos (2*q) = cos (2*a)*cos (2*b)*cos (2*c) +
      (if same then 1 else -1)*sin (2*a)*sin (2*c) →
    spinAngle (twoSpin a b c same)<spinAngle (oneSpin (R.readout () () p) q)


private theorem spinFails : ¬spinArena.Law legErased := by
  intro h
  let a : ℝ := π/24
  let b : ℝ := π/4
  let l : ℝ := π/3
  let target := sin (2*a)^2
  let score (x : ℝ) := cos (2*x)*cos (2*(l-x))
  have ha : 0<a := by dsimp [a]; linarith [pi_pos]
  have hb : 0<b := by dsimp [b]; linarith [pi_pos]
  have hl : 0<l := by dsimp [l]; linarith [pi_pos]
  have total : a+b+a=l := by dsimp [a,b,l]; ring
  have short : l<π/2 := by dsimp [l]; linarith [pi_pos]
  have hv : 0<sin (2*a) := sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [a]; linarith [pi_pos])
  have hu : sin (2*a)<1/2 := by
    rw [←sin_pi_div_six]
    change sin (2*(π/24))<sin (π/6)
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
  have initial : score 0 = -(1/2) := by
    simp only [score,mul_zero,cos_zero,one_mul,sub_zero]
    rw [show 2*l=π-π/3 by dsimp [l]; ring,cos_sub,cos_pi,sin_pi,cos_pi_div_three]
    ring
  have middle : score (l/2)=1/4 := by
    simp only [score,show 2*(l/2)=l by ring,show 2*(l-l/2)=l by ring,l,cos_pi_div_three]
    norm_num
  have low : score 0<target := by rw [initial]; dsimp [target]; nlinarith [sq_nonneg (sin (2*a))]
  have high : target<score (l/2) := by
    rw [middle]; dsimp [target]; nlinarith [sq_lt_sq' (by linarith : -(1/2)<sin (2*a)) hu]
  have cont : Continuous score := by unfold score; fun_prop
  obtain ⟨p,⟨p0,p1⟩,peq⟩ := intermediate_value_Icc (by linarith : 0≤l/2) cont.continuousOn ⟨low.le,high.le⟩
  have hp : 0<p := lt_of_le_of_ne p0 (by intro e; subst p; linarith)
  have hq : 0<l-p := by linarith
  have endpoint : cos (2*p)*cos (2*(l-p))=cos (2*a)*cos (2*b)*cos (2*a) +
      (if true then (1:ℝ) else -1)*sin (2*a)*sin (2*a) := by
    rw [show 2*b=π/2 by dsimp [b]; ring,cos_pi_div_two]
    simpa [score,target,pow_two] using peq
  have absurdity := h a b a p (l-p) true ha hb ha hp hq (by linarith) (by simp only [ite_true]; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩) endpoint
  have cb : 0≤cos b := (cos_pos_of_mem_Ioo (by dsimp [b]; constructor <;> linarith [pi_pos])).le
  have sb : 0≤sin b := (sin_pos_of_pos_of_lt_pi hb (by dsimp [b]; linarith [pi_pos])).le
  have non : 0≤spinAngle (twoSpin a b a true) := by
    unfold spinAngle
    apply mul_nonneg (by norm_num)
    apply arctan_nonneg.mpr
    apply div_nonneg
    · exact mul_nonneg sb (abs_nonneg _)
    · simpa [twoSpin] using cb
  simpa [legErased,realize,oneSpin,spinAngle] using lt_of_le_of_lt non absurdity

def evidenceOrder : Registration orderArena (type_of% (@equal_radius_angle_order)) where
  actual := pairActual
  bridge := Iff.rfl
  variation := ⟨@equal_radius_angle_order,pairErased,orderFails⟩
  sensitivity := SingleDependentReadout.sensitivity orderArena.Law pairActual pairErased orderFails
  dependence := pairDependence

def registrationOrder : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equal_radius_angle_order) (Realization pairSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.WaistSpinGap.equal_radius_angle_order.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.WaistSpinGap.evidenceOrder
  realizationSource := none
  generated := false
  arena := .source ⟨orderArena⟩
  objectArena := .source ⟨orderArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source orderArena ⟨evidenceOrder⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize pairSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for s : ℝ × ℝ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def evidenceSpin : Registration spinArena (type_of% (@waist_spin_strict)) where
  actual := legActual
  bridge := Iff.rfl
  variation := ⟨@waist_spin_strict,legErased,spinFails⟩
  sensitivity := SingleDependentReadout.sensitivity spinArena.Law legActual legErased spinFails
  dependence := legDependence

def registrationSpin : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@waist_spin_strict) (Realization legSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.WaistSpinGap.waist_spin_strict.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.WaistSpinGap.evidenceSpin
  realizationSource := none
  generated := false
  arena := .source ⟨spinArena⟩
  objectArena := .source ⟨spinArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source spinArena ⟨evidenceSpin⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize legSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for p : ℝ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body","body","body","arg","arg","fn","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.WrappedGyroscope.WaistSpinGap
