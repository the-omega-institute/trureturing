/- GID: D5/S3/ConceptDynamics/CIRPT/RoleSignature
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/CIRPT/RoleSignature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Four-bit signatures partition off-diagonal pairs and recover role counts. -/

import D5.S3.ConceptDynamics.CIRPT.UnifiedResidual
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/- Library-search audit trail (2026-09-04):
   * Repository searches for `axisOrdinal`, `roleSignature`, signature
     histograms, and generic off-diagonal pair finsets found no existing
     declarations; the CIRPT primitive bundle API is reused directly.
   * This Mathlib pin has no `Finset.any`. Exact hit
     `Finset.fold_op_rel_iff_or`, together with `decide_eq_true_eq` and
     `Bool.and_eq_true_iff`, supplies Boolean reflection for axis separation.
   * Pinned Mathlib exact hits `Finset.card_eq_sum_card_fiberwise` and
     `Finset.sum_card_fiberwise_eq_card_filter` supply the sixteen-class
     partition and the filtered per-role count identity. No counting lemma is
     reproved locally. -/

/-! # Role signatures of pairs

A primitive bundle assigns a Boolean signature with one bit per role to
each pair. A bit records whether any atom on its role distinguishes the pair.
For a finite state space the raw signature counts partition the ordered
off-diagonal pairs, and summing the counts with a given bit set recovers
the separation count for that role. The residual signature sets a role bit
when the current kernel relates the pair and the bundle separates it on
that role. Its histogram also partitions all ordered off-diagonal pairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.CIRPT

universe u

/-- Canonical bit coordinate for each CIRPT primitive role. -/
def axisOrdinal : PrimitiveAxis -> Fin 4
  | .cut => 0
  | .flow => 1
  | .admit => 2
  | .anchor => 3

/-- Decode a four-bit coordinate back to its CIRPT primitive role. -/
def axisOfOrdinal (ordinal : Fin 4) : PrimitiveAxis :=
  if ordinal = 0 then .cut
  else if ordinal = 1 then .flow
  else if ordinal = 2 then .admit
  else .anchor

/-- Decoding the canonical coordinate of a role returns that role. -/
@[simp] theorem axisOfOrdinal_axisOrdinal (axis : PrimitiveAxis) :
    axisOfOrdinal (axisOrdinal axis) = axis := by
  cases axis <;> rfl

namespace PrimitiveBundle

/-- Whether some atom on one role axis distinguishes the supplied pair. -/
def separatesOnAxis {X : Type u} (bundle : PrimitiveBundle X)
    (axis : PrimitiveAxis) (left right : X) : Bool :=
  let _ := bundle.indexFintype
  let _ := bundle.indexDecidableEq
  Finset.fold (fun left right => left || right) false
    (fun index =>
      decide ((bundle.atom index).axis = axis) &&
        decide (¬(bundle.atom index).kernel.relation left right)) Finset.univ

/-- Axis separation is true exactly when a role-matching atom distinguishes
the pair. -/
theorem separatesOnAxis_eq_true_iff
    {X : Type u} (bundle : PrimitiveBundle X)
    (axis : PrimitiveAxis) (left right : X) :
    bundle.separatesOnAxis axis left right = true <->
      ∃ index,
        (bundle.atom index).axis = axis ∧
          ¬(bundle.atom index).kernel.relation left right := by
  let _ := bundle.indexFintype
  let _ := bundle.indexDecidableEq
  unfold separatesOnAxis
  have foldCharacterization :=
    Finset.fold_op_rel_iff_or
      (op := fun left right : Bool => left || right)
      (r := fun _ actual : Bool => actual = true)
      (b := false)
      (f := fun index =>
        decide ((bundle.atom index).axis = axis) &&
          decide (¬(bundle.atom index).kernel.relation left right))
      (s := Finset.univ) (c := true) (by
        intro expected leftResult rightResult
        simp)
  simpa only [Bool.false_eq_true, false_or, Finset.mem_univ, true_and,
    Bool.and_eq_true_iff, decide_eq_true_eq] using foldCharacterization

/-- CIRPT-38 raw bundle signature: the four Boolean coordinates recording
which primitive roles separate a pair, without qualification by a current
kernel. -/
def roleSignature {X : Type u} (bundle : PrimitiveBundle X)
    (left right : X) : Fin 4 -> Bool :=
  fun coordinate =>
    bundle.separatesOnAxis (axisOfOrdinal coordinate) left right

/-- Bundle agreement is equivalent to a zero role signature. -/
theorem agrees_iff_roleSignature_zero
    {X : Type u} (bundle : PrimitiveBundle X) (left right : X) :
    bundle.agrees left right <->
      bundle.roleSignature left right = fun _ => false := by
  constructor
  · intro agrees
    funext coordinate
    apply Bool.eq_false_iff.mpr
    intro separated
    rcases (bundle.separatesOnAxis_eq_true_iff
      (axisOfOrdinal coordinate) left right).1 separated with
      ⟨index, _, notRelated⟩
    exact notRelated (agrees index)
  · intro signatureZero index
    by_contra notRelated
    have separated :
        bundle.roleSignature left right
          (axisOrdinal (bundle.atom index).axis) = true := by
      simp only [roleSignature, axisOfOrdinal_axisOrdinal]
      exact (bundle.separatesOnAxis_eq_true_iff
        (bundle.atom index).axis left right).2 ⟨index, rfl, notRelated⟩
    have zeroAtAxis := congrFun signatureZero
      (axisOrdinal (bundle.atom index).axis)
    rw [separated] at zeroAtAxis
    exact Bool.false_ne_true zeroAtAxis.symm

end PrimitiveBundle

/-- All ordered pairs of distinct elements of a finite type. -/
def offDiagonalPairs (X : Type u) [Fintype X] [DecidableEq X] : Finset (X × X) :=
  Finset.univ.filter fun pair => pair.1 ≠ pair.2

namespace PrimitiveBundle

/-- Off-diagonal pairs separated by at least one atom on a specified role axis. -/
def separationPairsOnAxis
    {X : Type u} [Fintype X] [DecidableEq X]
    (bundle : PrimitiveBundle X) (axis : PrimitiveAxis) : Finset (X × X) :=
  (offDiagonalPairs X).filter fun pair =>
    bundle.separatesOnAxis axis pair.1 pair.2 = true

/-- CIRPT-38 raw signature multiplicity among ordered off-diagonal pairs. -/
def signatureHistogram
    {X : Type u} [Fintype X] [DecidableEq X]
    (bundle : PrimitiveBundle X) (signature : Fin 4 -> Bool) : Nat :=
  ((offDiagonalPairs X).filter fun pair =>
    bundle.roleSignature pair.1 pair.2 = signature).card

/-- CIRPT-38: the sixteen raw bundle signatures partition all ordered
off-diagonal pairs. -/
theorem bundle_signature_partition
    {X : Type u} [Fintype X] [DecidableEq X]
    (bundle : PrimitiveBundle X) :
    ∑ signature, bundle.signatureHistogram signature =
      (offDiagonalPairs X).card := by
  classical
  simpa only [signatureHistogram] using
    (Finset.card_eq_sum_card_fiberwise
      (s := offDiagonalPairs X)
      (t := Finset.univ)
      (f := fun pair => bundle.roleSignature pair.1 pair.2)
      (by
        intro signature _
        exact Finset.mem_univ _)).symm

/-- CIRPT-38: summing raw bundle histogram classes whose role bit is true
recovers exactly the off-diagonal separation count for that role. -/
theorem bundle_signature_histogram_axis_count
    {X : Type u} [Fintype X] [DecidableEq X]
    (bundle : PrimitiveBundle X) (axis : PrimitiveAxis) :
    ∑ signature with signature (axisOrdinal axis) = true,
        bundle.signatureHistogram signature =
      (bundle.separationPairsOnAxis axis).card := by
  classical
  simpa only [signatureHistogram, separationPairsOnAxis, roleSignature,
    axisOfOrdinal_axisOrdinal, Finset.mem_filter, Finset.mem_univ, true_and] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (offDiagonalPairs X)
      (Finset.univ.filter fun signature : Fin 4 -> Bool =>
        signature (axisOrdinal axis) = true)
      (fun pair => bundle.roleSignature pair.1 pair.2))

/-- CIRPT-16 / CIRPT-IE-011 defect signature: bit `r` is set exactly when the
current kernel identifies the pair and bundle role `r` separates it. -/
def residualRoleSignature {X : Type u} (current : DecidableKernel X)
    (bundle : PrimitiveBundle X) (left right : X) : Fin 4 -> Bool :=
  fun coordinate =>
    decide (current.relation left right) &&
      bundle.separatesOnAxis (axisOfOrdinal coordinate) left right

/-- The finite restriction of the named bundle-role defect to ordered
off-diagonal pairs. -/
def roleDefectPairs
    {X : Type u} [Fintype X] [DecidableEq X]
    (current : DecidableKernel X) (bundle : PrimitiveBundle X)
    (axis : PrimitiveAxis) : Finset (X × X) :=
  (offDiagonalPairs X).filter fun pair =>
    (decide (current.relation pair.1 pair.2) &&
      bundle.separatesOnAxis axis pair.1 pair.2) = true

/-- The executable role-defect finset is exactly the off-diagonal restriction
of `bundleRoleDefect` from the unified residual calculus. -/
theorem mem_roleDefectPairs_iff
    {X : Type u} [Fintype X] [DecidableEq X]
    (current : DecidableKernel X) (bundle : PrimitiveBundle X)
    (axis : PrimitiveAxis) (pair : X × X) :
    pair ∈ bundle.roleDefectPairs current axis <->
      pair ∈ offDiagonalPairs X ∧
        pair ∈ bundleRoleDefect current bundle axis := by
  simp only [roleDefectPairs, Finset.mem_filter, bundleRoleDefect,
    Set.mem_ofPred_eq, Bool.and_eq_true_iff, decide_eq_true_eq,
    bundle.separatesOnAxis_eq_true_iff]

/-- CIRPT-16 / CIRPT-IE-011 exact multiplicity of one current-qualified
defect signature among ordered off-diagonal pairs. -/
def residualSignatureHistogram
    {X : Type u} [Fintype X] [DecidableEq X]
    (current : DecidableKernel X) (bundle : PrimitiveBundle X)
    (signature : Fin 4 -> Bool) : Nat :=
  ((offDiagonalPairs X).filter fun pair =>
    bundle.residualRoleSignature current pair.1 pair.2 = signature).card

/-- CIRPT-16 / CIRPT-IE-011: current-qualified defect signatures partition all
ordered off-diagonal pairs. -/
theorem four_role_signature_partition
    {X : Type u} [Fintype X] [DecidableEq X]
    (current : DecidableKernel X) (bundle : PrimitiveBundle X) :
    ∑ signature, bundle.residualSignatureHistogram current signature =
      (offDiagonalPairs X).card := by
  classical
  simpa only [residualSignatureHistogram] using
    (Finset.card_eq_sum_card_fiberwise
      (s := offDiagonalPairs X)
      (t := Finset.univ)
      (f := fun pair => bundle.residualRoleSignature current pair.1 pair.2)
      (by
        intro signature _
        exact Finset.mem_univ _)).symm

/-- CIRPT-IE-011: summing current-qualified histogram classes with role bit
`r` set gives the cardinality of the corresponding role defect `D_r`. -/
theorem residual_signature_histogram_role_count
    {X : Type u} [Fintype X] [DecidableEq X]
    (current : DecidableKernel X) (bundle : PrimitiveBundle X)
    (coordinate : Fin 4) :
    ∑ signature with signature coordinate = true,
        bundle.residualSignatureHistogram current signature =
      (bundle.roleDefectPairs current (axisOfOrdinal coordinate)).card := by
  classical
  simpa only [residualSignatureHistogram, roleDefectPairs,
    residualRoleSignature, Finset.mem_filter, Finset.mem_univ, true_and] using
    (Finset.sum_card_fiberwise_eq_card_filter
      (offDiagonalPairs X)
      (Finset.univ.filter fun signature : Fin 4 -> Bool =>
        signature coordinate = true)
      (fun pair => bundle.residualRoleSignature current pair.1 pair.2))

/-- CIRPT-16 / CIRPT-IE-011: a pair lies in the residual of the current kernel
against the bundle precisely when its current-qualified defect signature is
nonzero. This is the bridge consumed by CIRPT-IE-017. -/
theorem mem_kernelResidual_iff_residualRoleSignature_ne_zero
    {X : Type u} (current : DecidableKernel X) (bundle : PrimitiveBundle X)
    (pair : X × X) :
    pair ∈ kernelResidual current bundle.toKernel <->
      bundle.residualRoleSignature current pair.1 pair.2 ≠ fun _ => false := by
  constructor
  · rintro ⟨currentRelated, notAgrees⟩ signatureZero
    apply notAgrees
    apply (bundle.agrees_iff_roleSignature_zero pair.1 pair.2).2
    funext coordinate
    have zeroAt := congrFun signatureZero coordinate
    simpa [residualRoleSignature, currentRelated, roleSignature] using zeroAt
  · intro signatureNonzero
    constructor
    · by_contra notCurrentRelated
      apply signatureNonzero
      funext coordinate
      simp [residualRoleSignature, notCurrentRelated]
    · intro agrees
      apply signatureNonzero
      have rawZero :=
        (bundle.agrees_iff_roleSignature_zero pair.1 pair.2).1 agrees
      funext coordinate
      have separatedFalse :
          bundle.separatesOnAxis (axisOfOrdinal coordinate) pair.1 pair.2 =
            false := by
        exact congrFun rawZero coordinate
      simp [residualRoleSignature, separatedFalse]

private def boolPairResidualBundle : PrimitiveBundle (Bool × Bool) where
  Index := Bool
  indexFintype := inferInstance
  indexDecidableEq := inferInstance
  atom
    | false => ⟨.cut, cutKernel Prod.fst⟩
    | true => ⟨.flow, cutKernel Prod.snd⟩

private def boolPairCurrent : DecidableKernel (Bool × Bool) :=
  cutKernel fun _ => true

example :
    boolPairResidualBundle.residualSignatureHistogram boolPairCurrent
        (fun coordinate => coordinate = 0) = 4 ∧
      boolPairResidualBundle.residualSignatureHistogram boolPairCurrent
        (fun coordinate => coordinate = 1) = 4 ∧
      boolPairResidualBundle.residualSignatureHistogram boolPairCurrent
        (fun coordinate => coordinate = 0 || coordinate = 1) = 4 ∧
      boolPairResidualBundle.residualSignatureHistogram boolPairCurrent
        (fun _ => false) = 0 := by
  decide

#print axioms bundle_signature_partition
#print axioms bundle_signature_histogram_axis_count
#print axioms four_role_signature_partition
#print axioms mem_roleDefectPairs_iff
#print axioms residual_signature_histogram_role_count
#print axioms mem_kernelResidual_iff_residualRoleSignature_ne_zero

end PrimitiveBundle

end D5.S3.ConceptDynamics.CIRPT
