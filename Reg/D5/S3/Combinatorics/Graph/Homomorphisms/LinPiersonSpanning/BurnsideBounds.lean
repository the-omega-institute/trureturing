import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for the Burnside enumeration estimates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds

open Filter Topology
open LinPiersonClone
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev singleSignature := _root_.Reg.Support.SingleDependentReadout.signature

private theorem remainder_zero : nonidentityBurnsideRemainder 0 = 0 := by
  simp [nonidentityBurnsideRemainder]

private theorem remainder_two_pos : 0 < nonidentityBurnsideRemainder 2 := by
  let p : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hp : p ≠ 1 := by
    intro h
    have he := congrArg (fun q : Equiv.Perm (Fin 2) => q 0) h
    simp [p, Equiv.swap_apply_left] at he
  have hm : p ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 2)) :=
    Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩
  unfold nonidentityBurnsideRemainder
  calc
    0 < (2 : ℝ) ^ edgeOrbitCount p / (2 : ℝ) ^ (2 : ℕ).choose 2 := by positivity
    _ ≤ _ := Finset.single_le_sum
      (f := fun q => (2 : ℝ) ^ edgeOrbitCount q / (2 : ℝ) ^ (2 : ℕ).choose 2)
      (fun _ _ => by positivity) hm

private theorem remainder_diff :
    nonidentityBurnsideRemainder 0 ≠ nonidentityBurnsideRemainder 2 := by
  rw [remainder_zero]
  exact remainder_two_pos.ne

private theorem normalized_diff : normalizedGraphCount 0 ≠ normalizedGraphCount 2 := by
  rw [normalizedGraphCount_eq_one_add_remainder, normalizedGraphCount_eq_one_add_remainder]
  exact fun h => remainder_diff (add_left_cancel h)

private theorem rate_zero : burnsideRate 0 = 0 := by
  simp [burnsideRate]

private theorem rate_diff : burnsideRate 0 ≠ burnsideRate 1 := by
  have h : 0 < burnsideRate 1 := by
    unfold burnsideRate burnsideBase
    positivity
  exact rate_zero.trans_ne h.ne

namespace NormalizedCountLimit

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => normalizedGraphCount n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (R.readout () ()) atTop (𝓝 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := h
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have he := tendsto_nhds_unique h' hconst
  norm_num at he

def source_registration : Registration arena (type_of% (@normalizedGraphCount_tendsto_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalizedGraphCount_tendsto_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, normalized_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalizedGraphCount_tendsto_one) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NormalizedCountLimit")
    "normalizedGraphCount_tendsto_one_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NormalizedCountLimit")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => normalizedGraphCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizedCountLimit

namespace NonidentityLimit

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => nonidentityBurnsideRemainder n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (R.readout () ()) atTop (𝓝 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he := tendsto_nhds_unique h' hconst
  norm_num at he

def source_registration :
    Registration arena (type_of% (@nonidentityBurnsideRemainder_tendsto_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonidentityBurnsideRemainder_tendsto_zero, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, remainder_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nonidentityBurnsideRemainder_tendsto_zero) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NonidentityLimit")
    "nonidentityBurnsideRemainder_tendsto_zero_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NonidentityLimit")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => nonidentityBurnsideRemainder n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonidentityLimit

namespace GeometricRateLimit

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => burnsideRate n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (R.readout () ()) atTop (𝓝 0)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := h
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he := tendsto_nhds_unique h' hconst
  norm_num at he

def source_registration : Registration arena (type_of% (@burnsideRate_tendsto_zero)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@burnsideRate_tendsto_zero, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 1, rate_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@burnsideRate_tendsto_zero) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "GeometricRateLimit")
    "burnsideRate_tendsto_zero_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "GeometricRateLimit")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => burnsideRate n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GeometricRateLimit

namespace IdentityTerm

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => nonidentityBurnsideRemainder n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, normalizedGraphCount n = 1 + R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0
  change normalizedGraphCount 0 = 1 + (-1 : ℝ) at hb
  linarith [one_le_normalizedGraphCount 0]

def source_registration :
    Registration arena (type_of% (@normalizedGraphCount_eq_one_add_remainder)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalizedGraphCount_eq_one_add_remainder, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, remainder_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalizedGraphCount_eq_one_add_remainder) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "IdentityTerm")
    "normalizedGraphCount_eq_one_add_remainder_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "IdentityTerm")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => nonidentityBurnsideRemainder n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IdentityTerm

namespace NonnegativeRemainder

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => nonidentityBurnsideRemainder n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0
  change (0 : ℝ) ≤ -1 at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@remainder_nonneg)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_nonneg, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, remainder_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@remainder_nonneg) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NonnegativeRemainder")
    "remainder_nonneg_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NonnegativeRemainder")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => nonidentityBurnsideRemainder n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NonnegativeRemainder

namespace NormalizedLowerBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => normalizedGraphCount n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 1 ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0
  change (1 : ℝ) ≤ 0 at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@one_le_normalizedGraphCount)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_le_normalizedGraphCount, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, normalized_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_le_normalizedGraphCount) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NormalizedLowerBound")
    "one_le_normalizedGraphCount_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NormalizedLowerBound")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => normalizedGraphCount n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizedLowerBound

namespace FiniteMajorant

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => nonidentityBurnsideRemainder n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () n ≤ ∑ k ∈ Finset.Ico 2 (n + 1), (burnsideRate n) ^ k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0
  change (1 : ℝ) ≤ ∑ k ∈ Finset.Ico 2 (0 + 1), (burnsideRate 0) ^ k at hb
  have he : Finset.Ico 2 (0 + 1) = (∅ : Finset ℕ) := by decide
  rw [he, Finset.sum_empty] at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@remainder_le_finite_geometric_sum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_le_finite_geometric_sum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, remainder_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@remainder_le_finite_geometric_sum) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "FiniteMajorant")
    "remainder_le_finite_geometric_sum_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "FiniteMajorant")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => nonidentityBurnsideRemainder n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteMajorant

namespace GeometricTail

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => nonidentityBurnsideRemainder n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, burnsideRate n < 1 →
    R.readout () () n ≤ burnsideRate n ^ 2 / (1 - burnsideRate n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 0 (by rw [rate_zero]; norm_num)
  change (1 : ℝ) ≤ burnsideRate 0 ^ 2 / (1 - burnsideRate 0) at hb
  rw [rate_zero] at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@remainder_le_geometric_tail)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_le_geometric_tail, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, remainder_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@remainder_le_geometric_tail) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "GeometricTail")
    "remainder_le_geometric_tail_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "GeometricTail")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => nonidentityBurnsideRemainder n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end GeometricTail

namespace UniformRateBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => burnsideRate n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 24 ≤ n → R.readout () () n < 3 / 5

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h (n := 24) (by decide)
  change (1 : ℝ) < 3 / 5 at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@burnsideRate_lt_three_fifths)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@burnsideRate_lt_three_fifths, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 1, rate_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@burnsideRate_lt_three_fifths) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "UniformRateBound")
    "burnsideRate_lt_three_fifths_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "UniformRateBound")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => burnsideRate n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformRateBound

namespace UniformRemainderBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => nonidentityBurnsideRemainder n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 24 ≤ n → R.readout () () n < 9 / 10

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h (n := 24) (by decide)
  change (1 : ℝ) < 9 / 10 at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@remainder_lt_nine_tenths)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@remainder_lt_nine_tenths, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 2, remainder_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@remainder_lt_nine_tenths) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "UniformRemainderBound")
    "remainder_lt_nine_tenths_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "UniformRemainderBound")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => nonidentityBurnsideRemainder n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UniformRemainderBound

private theorem count_pos (n : ℕ) : (0 : ℝ) < graphCount n := by
  exact_mod_cast Nat.card_pos_iff.mpr
    (show Nonempty (GraphClass n) ∧ Finite (GraphClass n) from
      ⟨⟨Quotient.mk _ ⊥⟩, inferInstance⟩)

private theorem adjacent_ratio_pos (n : ℕ) (hn : 0 < n) :
    0 < (n : ℝ) * graphCount n / graphCount (n + 1) :=
  div_pos (mul_pos (by exact_mod_cast hn) (count_pos n)) (count_pos (n + 1))

private theorem adjacent_ratio_diff :
    ((0 : ℕ) : ℝ) * graphCount 0 / graphCount (0 + 1) ≠
      ((1 : ℕ) : ℝ) * graphCount 1 / graphCount (1 + 1) := by
  simpa only [Nat.cast_zero, zero_mul, zero_div] using (adjacent_ratio_pos 1 (by decide)).ne

namespace ExplicitAdjacentBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => (n : ℝ) * graphCount n / graphCount (n + 1))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1300) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 24 ≤ n → R.readout () () n ≤
    2 * ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 24 (by decide)
  change (1300 : ℝ) ≤ 2 * (24 * (24 + 1) * (1 / 2 : ℝ) ^ (24 : ℕ)) at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@adjacentGraphCount_ratio_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacentGraphCount_ratio_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 0, 1, adjacent_ratio_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@adjacentGraphCount_ratio_le) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "ExplicitAdjacentBound")
    "adjacentGraphCount_ratio_le_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "ExplicitAdjacentBound")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => (n : ℝ) * graphCount n / graphCount (n + 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ExplicitAdjacentBound

namespace NormalizedAdjacentLimit

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n =>
    ((n : ℝ) * graphCount n / graphCount (n + 1)) /
      ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Tendsto (R.readout () ()) atTop (𝓝 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) := h
  have he := tendsto_nhds_unique h' (tendsto_const_nhds (x := (0 : ℝ)))
  norm_num at he

def source_registration :
    Registration arena (type_of% (@adjacentGraphCount_normalized_ratio_tendsto_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacentGraphCount_normalized_ratio_tendsto_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 1, ?_⟩
    change (((0 : ℕ) : ℝ) * graphCount 0 / graphCount (0 + 1)) /
      (((0 : ℕ) : ℝ) * ((0 : ℕ) + 1) * (1 / 2 : ℝ) ^ (0 : ℕ)) ≠
      (((1 : ℕ) : ℝ) * graphCount 1 / graphCount (1 + 1)) /
        (((1 : ℕ) : ℝ) * ((1 : ℕ) + 1) * (1 / 2 : ℝ) ^ (1 : ℕ))
    rw [Nat.cast_zero, zero_mul, zero_div, zero_mul, zero_div]
    exact (div_pos (adjacent_ratio_pos 1 (by decide)) (by positivity)).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@adjacentGraphCount_normalized_ratio_tendsto_one) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NormalizedAdjacentLimit")
    "adjacentGraphCount_normalized_ratio_tendsto_one_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "NormalizedAdjacentLimit")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n =>
    ((n : ℝ) * graphCount n / graphCount (n + 1)) /
      ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormalizedAdjacentLimit

private theorem identity_fixedPairCount (n : ℕ) :
    Nat.card {e : PossibleEdge (Fin n) // permuteEdge 1 e = e} = n.choose 2 := by
  have h (e : PossibleEdge (Fin n)) : permuteEdge 1 e = e := by
    apply Subtype.ext
    change Sym2.map id e.val = e.val
    rw [Sym2.map_id, id_eq]
  let equiv : {e : PossibleEdge (Fin n) // permuteEdge 1 e = e} ≃ PossibleEdge (Fin n) :=
    { toFun := Subtype.val
      invFun := fun e => ⟨e, h e⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Sym2.card_subtype_not_diag,
    Fintype.card_fin]

private theorem swap_support_size :
    (Equiv.swap (0 : Fin 3) 1).support.card = 2 :=
  Equiv.Perm.card_support_swap (by decide)

namespace OrbitCount

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => n.choose 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (p : Equiv.Perm (Fin n)),
    2 * edgeOrbitCount p ≤ R.readout () () n +
      Nat.card {e : PossibleEdge (Fin n) // permuteEdge p e = e}

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 2 1
  change 2 * edgeOrbitCount (1 : Equiv.Perm (Fin 2)) ≤ 0 +
    Nat.card {e : PossibleEdge (Fin 2) // permuteEdge 1 e = e} at hb
  rw [edgeOrbitCount_one, identity_fixedPairCount] at hb
  change 2 ≤ 1 at hb
  omega

def source_registration : Registration arena (type_of% (@twice_edgeOrbitCount_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@twice_edgeOrbitCount_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change (0 : ℕ).choose 2 ≠ (2 : ℕ).choose 2
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@twice_edgeOrbitCount_le) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "OrbitCount")
    "twice_edgeOrbitCount_le_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "OrbitCount")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => n.choose 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrbitCount

namespace FixedPairs

abbrev signature : Signature :=
  singleSignature ℕ (fun n => Equiv.Perm (Fin n)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ p => (p.support.card : ℝ) / 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (p : Equiv.Perm (Fin n)),
    (Nat.card {e : PossibleEdge (Fin n) // permuteEdge p e = e} : ℝ) ≤
      ((n - p.support.card).choose 2 : ℝ) + R.readout () n p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 2 1
  change (Nat.card {e : PossibleEdge (Fin 2) // permuteEdge 1 e = e} : ℝ) ≤
    ((2 - (1 : Equiv.Perm (Fin 2)).support.card).choose 2 : ℝ) + (-1) at hb
  rw [identity_fixedPairCount, Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero] at hb
  have hc : (2 : ℕ).choose 2 = 1 := by decide
  rw [hc] at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@fixedEdgeCount_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixedEdgeCount_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨3, 1, Equiv.swap 0 1, ?_⟩
    change ((1 : Equiv.Perm (Fin 3)).support.card : ℝ) / 2 ≠
      ((Equiv.swap (0 : Fin 3) 1).support.card : ℝ) / 2
    rw [Equiv.Perm.support_one, Finset.card_empty, swap_support_size]
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixedEdgeCount_le) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "FixedPairs")
    "fixedEdgeCount_le_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "FixedPairs")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => (p.support.card : ℝ) / 2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FixedPairs

namespace SupportDeficit

abbrev signature : Signature :=
  singleSignature ℕ (fun n => Equiv.Perm (Fin n)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => (p.support.card : ℝ) * (2 * (n : ℝ) - p.support.card - 2) / 4)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (p : Equiv.Perm (Fin n)),
    R.readout () n p ≤ (n.choose 2 : ℝ) - (edgeOrbitCount p : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 3 1
  change (1 : ℝ) ≤ ((3 : ℕ).choose 2 : ℝ) -
    (edgeOrbitCount (1 : Equiv.Perm (Fin 3)) : ℝ) at hb
  rw [edgeOrbitCount_one, sub_self] at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@edgeOrbitCount_deficit_of_support)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeOrbitCount_deficit_of_support, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨3, 1, Equiv.swap 0 1, ?_⟩
    change (((1 : Equiv.Perm (Fin 3)).support.card : ℝ) *
      (2 * (3 : ℝ) - (1 : Equiv.Perm (Fin 3)).support.card - 2) / 4) ≠
      (((Equiv.swap (0 : Fin 3) 1).support.card : ℝ) *
        (2 * (3 : ℝ) - (Equiv.swap (0 : Fin 3) 1).support.card - 2) / 4)
    rw [Equiv.Perm.support_one, Finset.card_empty, swap_support_size]
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@edgeOrbitCount_deficit_of_support) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "SupportDeficit")
    "edgeOrbitCount_deficit_of_support_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "SupportDeficit")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ n p => (p.support.card : ℝ) * (2 * (n : ℝ) - p.support.card - 2) / 4)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportDeficit

namespace LinearDeficit

abbrev signature : Signature :=
  singleSignature ℕ (fun n => Equiv.Perm (Fin n)) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ n p => (p.support.card : ℝ) * ((n : ℝ) - 2) / 4) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (p : Equiv.Perm (Fin n)),
    R.readout () n p ≤ (n.choose 2 : ℝ) - (edgeOrbitCount p : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 3 1
  change (1 : ℝ) ≤ ((3 : ℕ).choose 2 : ℝ) -
    (edgeOrbitCount (1 : Equiv.Perm (Fin 3)) : ℝ) at hb
  rw [edgeOrbitCount_one, sub_self] at hb
  norm_num at hb

def source_registration : Registration arena (type_of% (@edgeOrbitCount_deficit)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edgeOrbitCount_deficit, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨3, 1, Equiv.swap 0 1, ?_⟩
    change (((1 : Equiv.Perm (Fin 3)).support.card : ℝ) * ((3 : ℝ) - 2) / 4) ≠
      (((Equiv.swap (0 : Fin 3) 1).support.card : ℝ) * ((3 : ℝ) - 2) / 4)
    rw [Equiv.Perm.support_one, Finset.card_empty, swap_support_size]
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@edgeOrbitCount_deficit) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "LinearDeficit")
    "edgeOrbitCount_deficit_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "LinearDeficit")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ n p => (p.support.card : ℝ) * ((n : ℝ) - 2) / 4)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LinearDeficit

namespace SupportCardinality

abbrev signature : Signature :=
  singleSignature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ n k => n ^ k) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n k : ℕ,
    Nat.card {p : Equiv.Perm (Fin n) // p.support.card = k} ≤ R.readout () n k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h 2 0
  change Nat.card {p : Equiv.Perm (Fin 2) // p.support.card = 0} ≤ 0 at hb
  have hp : 0 < Nat.card {p : Equiv.Perm (Fin 2) // p.support.card = 0} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, by simp [Equiv.Perm.support_one]⟩⟩, inferInstance⟩
  exact (Nat.not_lt_zero 0) (hp.trans_le hb)

def source_registration :
    Registration arena (type_of% (@card_permutations_with_support_size_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_permutations_with_support_size_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨2, 0, 1, ?_⟩
    change (2 : ℕ) ^ (0 : ℕ) ≠ 2 ^ (1 : ℕ)
    decide

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@card_permutations_with_support_size_le) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "SupportCardinality")
    "card_permutations_with_support_size_le_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
      "SupportCardinality")
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n k => n ^ k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportCardinality

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
