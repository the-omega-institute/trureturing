import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.LogScaleCountInversion
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.LogScaleCountInversion
open _root_.D5.S3.Observer.Conditioning.LogScaleCountInversion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open Filter Topology

abbrev scanSignature := SingleDependentReadout.signature Unit (fun _ => Scan) (fun _ => (ℕ → ℝ))
def measured : Realization scanSignature :=
  realize scanSignature (fun _ _ p => observed p) (fun e => nomatch e)
def erased : Realization scanSignature :=
  realize scanSignature (fun _ _ _ => fun _ => 1) (fun e => nomatch e)

private def intensity (n : ℕ) : ℝ := (n:ℝ)+1

private theorem positive (n : ℕ) : 0 < intensity n := by unfold intensity; positivity

private def grid (n : ℕ) : Window where
  displacement j := (j:ℝ)/intensity n
  count a := a*intensity n
  nonnegative _ := ( div_nonneg (Nat.cast_nonneg _) (positive n).le)
  brackets _ _ _ := div_le_iff₀ (positive n)

private def trial (h : ℕ) : Scan where
  input n _ := grid n
  last _ := h
  intensity := intensity

private theorem counts (h : ℕ) : localCounts (trial h) := by
  intro a _ ε pos
  exact Filter.Eventually.of_forall fun n _ _ => by
    change |a*intensity n/intensity n-a| < ε
    rw [mul_div_cancel_right₀ _ (positive n).ne',sub_self,abs_zero]
    exact pos

private theorem growth : Filter.Tendsto intensity Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨m,hm⟩ := exists_nat_gt b
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  have h : (m:ℝ)≤n := by exact_mod_cast hn
  dsimp [intensity]
  linarith

private theorem depends : ObservationalDependence scanSignature measured := by
  intro _
  refine ⟨(),trial 0,trial 1,?_⟩
  change observed (trial 0) ≠ observed (trial 1)
  intro eq
  have v := congrFun eq 0
  norm_num [observed,trial,grid,intensity] at v

abbrev scanArena : Arena where
  signature := scanSignature
  Law observer := ∀ (p : Scan) (_ : ∀ n, 0<p.intensity n)
    (_ : Filter.Tendsto p.intensity Filter.atTop Filter.atTop) (_ : localCounts p)
    (target : ℝ) (_ : Filter.Tendsto (fun n => (p.last n:ℝ)/p.intensity n) Filter.atTop (nhds target)),
    Filter.Tendsto (observer.readout () () p) Filter.atTop (nhds target) ∧
    ∀ ε : ℝ, 0<ε → ∀ᶠ n in Filter.atTop, ∀ k ≤ p.last n, (p.input n k).displacement 1 < ε

private theorem erased_fails : ¬scanArena.Law erased := by
  intro law
  have index : Filter.Tendsto (fun n => ((trial 0).last n:ℝ)/(trial 0).intensity n)
      Filter.atTop (nhds 0) := by simp [trial]
  have bad := (law (trial 0) positive growth (counts 0) 0 index).1
  change Filter.Tendsto (fun _ : ℕ => (1:ℝ)) Filter.atTop (nhds 0) at bad
  have eq : (1:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds bad
  norm_num at eq

def registrationEvidence : Registration scanArena (type_of% (@count_to_mesh)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@count_to_mesh, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity scanArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@count_to_mesh) (Realization scanSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.LogScaleCountInversion.count_to_mesh.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.LogScaleCountInversion.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scanArena⟩
  objectArena := .source ⟨scanArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scanArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scanSignature (fun _ _ p => observed p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the actual sequence of final-index height displacements.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.LogScaleCountInversion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","fn","arg","fn","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.LogScaleCountInversion
