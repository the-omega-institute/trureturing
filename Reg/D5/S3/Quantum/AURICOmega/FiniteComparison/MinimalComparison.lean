import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
import Reg.Support.UniverseSingleReadout

/-! Observations of the kernel of the three-letter permutations and of the two numbers that are
bounded below. The rejected families have the value zero, for the rank in one of its two clauses. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
open Omega (FiniteRatio)
open Omega.FiniteHeap

private theorem nativeEq {α : Type} {a b : α} (h : Omega.Eq a b) : a = b :=
  Omega.Eq.rec rfl h

private def isZero (n : Omega.Int) : Bool :=
  Omega.Int.rec (fun n => Omega.Nat.rec true (fun _ _ => false) n) (fun _ => false) n

private def isZeroNat (n : Omega.Nat) : Bool :=
  Omega.Nat.rec true (fun _ _ => false) n

/-- A permutation that fixes none of the three letters. -/
private abbrev cycle : Perm := Perm.decode Omega.Nat.zero.succ.succ.succ

private theorem one_ne_zero (h : FiniteRatio.Equivalent FiniteRatio.one FiniteRatio.zero) :
    False :=
  Bool.false_ne_true (congrArg isZero (nativeEq h))

namespace ThreeLetters

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Perm)
    (fun _ => Perm) (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => Perm.kernel p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := Omega.And (Comparison Perm.op Perm.kernel)
      (Omega.And
        (∀ g h : Perm,
          Omega.Eq (R.readout () g h) (Perm.kernel Perm.id (Perm.mul (Perm.inv g) h)))
        (∀ m : Omega.Nat,
          Omega.Iff
            (Omega.KernelRank.FactorsThrough (fun g h => (Perm.kernel g h).toRatio) m)
            (Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ m)))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Bool.false_ne_true (congrArg (fun q : FiniteRatio => isZero q.num)
    (nativeEq (h.right.left Perm.id Perm.id))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Perm.id, Perm.id, cycle, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : FiniteRatio => isZero q.num) h)

def family : Registration arena (type_of% @three_letter_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_letter_comparison, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_letter_comparison) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.ThreeLetters.three_letter_comparison
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.ThreeLetters.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => Perm.kernel p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ThreeLetters

namespace RankBound

/-- The first role observes the bound for a kernel with a nonzero row sum, and the second role the
bound for a kernel with the comparison laws. -/
abbrev signature : Signature where
  Params := Unit
  State _ := Omega.Nat
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Omega.Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ x => x)
    (fun e => nomatch e)

/-- The observation of one role is replaced by zero. -/
def rejected (i : Bool) : Realization signature :=
  realize signature (fun j _ x => if j = i then Omega.Nat.zero else x) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X : Type} {op : X → X → X → X} {K : X → X → FiniteRatio}
    {n : Omega.Nat} (points : Enumeration X n) (m : Omega.Nat)
    (_ : Omega.KernelRank.FactorsThrough (fun x y => (K x y).toRatio) m),
    Omega.And
      ((Omega.Heap.mk op : Omega.Heap X Omega.Eq).Laws →
        (∀ x y, (K x y).Equivalent (K y x)) →
        (∀ x y, (K x y).Equivalent (K x x) → Omega.Eq x y) →
        (∀ x y u v, (K (op x u v) (op y u v)).Equivalent (K x y)) →
        (∀ x y u v, (K (op u v x) (op u v y)).Equivalent (K x y)) →
        Omega.Exists (fun x => Omega.Exists (fun y => Omega.Exists (fun z =>
          Omega.Not (Omega.Eq (op x y z) (op z y x))))) →
        Omega.Exists (fun y => Omega.Not ((Omega.FactorRank.sum Omega.rationalRing
          (fun i => K (points.point i) y) n).Equivalent FiniteRatio.zero)) →
        Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ (R.readout true () m))
      (ComparisonLaws op K →
        Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ (R.readout false () m))

/-- The kernel of the permutations of three letters has a nonzero row sum. -/
theorem row_sum_ne_zero : Omega.Not ((Omega.FactorRank.sum Omega.rationalRing
    (fun i => Perm.kernel (Perm.enumeration.point i) Perm.id)
    Omega.Nat.zero.succ.succ.succ.succ.succ.succ).Equivalent FiniteRatio.zero) :=
  fun h => (Bool.false_ne_true (congrArg isZero (nativeEq h))).elim

theorem rejected_law (i : Bool) : ¬ arena.Law (rejected i) := by
  intro h
  have both := h (op := Perm.op) Perm.enumeration _
    ((three_letter_comparison.right.right _).mpr (Omega.Nat.le_refl _))
  have laws := Perm.comparison.toComparisonLaws
  cases i
  · exact (Omega.Nat.not_succ_le_zero _ (both.right laws)).elim
  · exact (Omega.Nat.not_succ_le_zero _ (both.left laws.heap laws.symm
      (Comparison.separates laws.toSignedComparisonLaws) laws.right laws.left laws.noncommutative
      (Omega.Exists.intro Perm.id row_sum_ne_zero))).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Omega.Nat.zero.succ, Omega.Nat.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroNat h)

def family : Registration arena (type_of% @comparison_rank_ge_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@comparison_rank_ge_five, rejected true, rejected_law true⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, ?_, rejected_law i⟩
      · intro j hj
        funext p x
        exact (ite_eq_right hj).symm
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comparison_rank_ge_five) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.RankBound.comparison_rank_ge_five
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.RankBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RankBound

namespace PointBound

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Unit)
    (fun _ => Omega.Nat) (fun _ => Omega.Nat)

def actual : Realization signature :=
  realize signature (fun _ _ x => x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => Omega.Nat.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X : Type} {op : X → X → X → X} (_ : (Omega.Heap.mk op : Omega.Heap X Omega.Eq).Laws)
    (_ : Omega.Exists (fun x => Omega.Exists (fun y => Omega.Exists (fun z =>
      Omega.Not (Omega.Eq (op x y z) (op z y x))))))
    {n : Omega.Nat} (_ : Enumeration X n),
    Omega.Nat.le Omega.Nat.zero.succ.succ.succ.succ.succ.succ (R.readout () () n)

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Omega.Nat.not_succ_le_zero _
    (h Perm.comparison.heap Perm.comparison.noncommutative Perm.enumeration)).elim

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), Omega.Nat.zero.succ, Omega.Nat.zero, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg isZeroNat h)

def family : Registration arena (type_of% @comparison_points_ge_six) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@comparison_points_ge_six, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@comparison_points_ge_six) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.PointBound.comparison_points_ge_six
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.PointBound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PointBound

namespace Uniqueness

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature
    (Perm)
    (fun _ => Perm) (fun _ => FiniteRatio)

def actual : Realization signature :=
  realize signature (fun _ p x => Perm.kernel p x)
    (fun e => nomatch e)

/-- Every observation is replaced by one fixed value. -/
def rejected : Realization signature :=
  realize signature (fun _ _ _ => FiniteRatio.zero) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {X : Type} {op : X → X → X → X} {K : X → X → FiniteRatio}
    (_ : ComparisonLaws op K) {n : Omega.Nat} (_ : Enumeration X n)
    (_ : Omega.Nat.le n Omega.Nat.zero.succ.succ.succ.succ.succ.succ)
    (_ : Omega.KernelRank.FactorsThrough (fun x y => (K x y).toRatio)
      Omega.Nat.zero.succ.succ.succ.succ.succ),
    Omega.Exists (fun φ : Perm → X =>
      Omega.And (∀ g h, Omega.Eq (φ g) (φ h) → Omega.Eq g h)
        (Omega.And (∀ x, Omega.Exists (fun g => Omega.Eq (φ g) x))
          (Omega.And
            (∀ g h k, Omega.Eq (φ (Perm.op g h k)) (op (φ g) (φ h) (φ k)))
            (∀ g h, (K (φ g) (φ h)).Equivalent (R.readout () g h)))))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Omega.Exists.elim
    (h Perm.comparison.toComparisonLaws Perm.enumeration (Omega.Nat.le_refl _)
      ((three_letter_comparison.right.right _).mpr (Omega.Nat.le_refl _)))
    (fun φ e => one_ne_zero (FiniteRatio.equivalent_trans
      (FiniteRatio.equivalent_symm
        ((Perm.comparison.one_iff (φ Perm.id) (φ Perm.id)).mpr Omega.rfl))
      (e.right.right.right Perm.id Perm.id)))

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨Perm.id, Perm.id, cycle, ?_⟩
  intro h
  exact Bool.false_ne_true (congrArg (fun q : FiniteRatio => isZero q.num) h)

def family : Registration arena (type_of% @minimal_comparison_unique) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimal_comparison_unique, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimal_comparison_unique) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.Uniqueness.minimal_comparison_unique
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison.Uniqueness.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => Perm.kernel p x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
    definition := none
    coordinates := #[9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "body", "body", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Uniqueness

end Reg.D5.S3.Quantum.AURICOmega.FiniteComparison.MinimalComparison
