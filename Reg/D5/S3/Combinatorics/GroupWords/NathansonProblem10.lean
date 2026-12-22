import D5.S3.Combinatorics.GroupWords.NathansonProblem10
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audit draft for the minimal supports in `NathansonProblem10.result`. -/

namespace Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10

open _root_.D5.S3.Combinatorics.GroupWords.NathansonProblem10
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

set_option autoImplicit false
universe u

private abbrev Parameters := Σ S : Type u, Σ _ : Semigroup S, ℕ

-- The universe-polymorphic form of the single-readout signature.
private abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set (Finset p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (_ : Unit) (p : Parameters.{u}) (x : p.1) : Set (Finset p.1) :=
  @minimalSupports p.1 p.2.1 p.2.2 x

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S],
    ((∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : S, Infinite (Rep univ n x)) ∧
      spectrumFamily S = {univ}) ↔
    (∃ x : S, Infinite (BinaryFiber x)) ∧
      ∀ n (x : S), (r.readout () ⟨S, s, n⟩ x).Finite

private abbrev Sample := ULift.{u} ℕ

private local instance sampleSemigroup : Semigroup Sample.{u} where
  mul a _ := a
  mul_assoc _ _ _ := rfl

private theorem sample_orderedProd (n : ℕ) (v : Fin (n + 1) → Sample.{u}) :
    orderedProd n v = v 0 := by
  cases n with
  | zero => exact orderedProd_zero v
  | succ n =>
    conv_lhs => rw [← Fin.cons_self_tail v, orderedProd_cons]
    rfl

private theorem sample_minimalSupports (n : ℕ) (x : Sample.{u}) :
    minimalSupports n x = ({({x} : Finset Sample.{u})} : Set (Finset Sample.{u})) := by
  classical
  have hsingle : x ∈ hfold (({x} : Finset Sample.{u}) : Set Sample.{u}) n :=
    ⟨⟨fun _ => x, fun _ => Finset.mem_singleton_self x, sample_orderedProd n _⟩⟩
  ext F
  change Minimal (fun G : Finset Sample.{u} => x ∈ hfold (G : Set Sample.{u}) n) F ↔ F = {x}
  refine minimal_iff_eq hsingle ?_
  intro G h
  apply Finset.singleton_subset_iff.mpr
  show x ∈ G
  obtain ⟨⟨v, hv, hprod⟩⟩ := h
  exact (sample_orderedProd n v).symm.trans hprod ▸ hv 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let zero : Sample.{u} := ⟨0⟩
  have binary : Infinite (BinaryFiber zero) :=
    Infinite.of_injective (fun k : ℕ => (⟨(zero, ⟨k⟩), rfl⟩ : BinaryFiber zero))
      (fun _ _ h => congrArg (fun p : BinaryFiber zero => p.val.2.down) h)
  have left := (@result.{u} Sample.{u} sampleSemigroup).mpr
    ⟨⟨zero, binary⟩, fun n x => by
      rw [sample_minimalSupports n x]
      exact finite_singleton _⟩
  have finite := ((law (S := Sample.{u})).mp left).2 0 zero
  change (univ : Set (Finset Sample.{u})).Finite at finite
  have infinite : (univ : Set (Finset Sample.{u})).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ({(⟨k⟩ : Sample.{u})} : Finset Sample.{u}))
      (fun _ _ h => congrArg ULift.down (Finset.singleton_inj.mp h))
      (fun _ => mem_univ _)
  exact infinite finite

def family : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    classical
    let zero : Sample.{u} := ⟨0⟩
    let one : Sample.{u} := ⟨1⟩
    refine ⟨⟨Sample.{u}, sampleSemigroup, 0⟩, zero, one, ?_⟩
    change minimalSupports 0 zero ≠ minimalSupports 0 one
    rw [sample_minimalSupports 0 zero, sample_minimalSupports 0 one]
    intro h
    have hmem : ({zero} : Finset Sample.{u}) ∈ ({({one} : Finset Sample.{u})} : Set _) :=
      h ▸ mem_singleton ({zero} : Finset Sample.{u})
    have hdown : (0 : ℕ) = 1 := congrArg ULift.down
      (Finset.singleton_inj.mp (mem_singleton_iff.mp hmem))
    exact Nat.zero_ne_one hdown

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- Enter S and its instance, then the right sides of Iff and And.
      -- Enter n and x, then select the set argument of Set.Finite.
      path := #["body", "body", "arg", "arg", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def sampleZero : Sample.{u} := ⟨0⟩
private def sampleOne : Sample.{u} := ⟨1⟩

private theorem sample_zero_ne_one : sampleZero.{u} ≠ sampleOne.{u} := by
  intro h
  exact Nat.zero_ne_one (congrArg ULift.down h)

namespace SupportClassifier

private abbrev Parameters := Σ S : Type u, Σ _ : Semigroup S, ℕ

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => p.1)
    (fun p => Set (Finset p.1))

private def observe (_ : Unit) (p : Parameters.{u}) (x : p.1) : Set (Finset p.1) :=
  @minimalSupports p.1 p.2.1 p.2.2 x

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S] (n : ℕ) (x : S),
    (r.readout () ⟨S, s, n⟩ x).Finite ↔
      ∀ A : ℕ → Set S, StrictAnti A → (∀ j, x ∈ hfold (A j) n) → x ∈ hfold (⋂ j, A j) n

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have finiteActual : (minimalSupports 0 sampleZero.{u}).Finite := by
    rw [sample_minimalSupports 0 sampleZero]
    exact finite_singleton _
  have preserves := (finite_minimalSupports_iff_preserves_strictAnti 0 sampleZero.{u}).mp
    finiteActual
  have finiteRejected := (@law Sample.{u} sampleSemigroup 0 sampleZero.{u}).mpr preserves
  change (univ : Set (Finset Sample.{u})).Finite at finiteRejected
  have infiniteRejected : (univ : Set (Finset Sample.{u})).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ({(⟨k⟩ : Sample.{u})} : Finset Sample.{u}))
      (fun _ _ h => congrArg ULift.down (Finset.singleton_inj.mp h))
      (fun _ => mem_univ _)
  exact infiniteRejected finiteRejected

def family : Registration arena.{u}
    (type_of% (@finite_minimalSupports_iff_preserves_strictAnti.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_minimalSupports_iff_preserves_strictAnti.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    classical
    refine ⟨⟨Sample.{u}, sampleSemigroup, 0⟩, sampleZero.{u}, sampleOne.{u}, ?_⟩
    change minimalSupports 0 sampleZero.{u} ≠ minimalSupports 0 sampleOne.{u}
    rw [sample_minimalSupports 0 sampleZero, sample_minimalSupports 0 sampleOne]
    intro h
    have hmem : ({sampleZero.{u}} : Finset Sample.{u}) ∈
        ({({sampleOne.{u}} : Finset Sample.{u})} : Set _) :=
      h ▸ mem_singleton ({sampleZero.{u}} : Finset Sample.{u})
    exact sample_zero_ne_one (Finset.singleton_inj.mp (mem_singleton_iff.mp hmem))

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_minimalSupports_iff_preserves_strictAnti.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.finite_minimalSupports_iff_preserves_strictAnti.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.SupportClassifier.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- Enter S, its instance, n, and x. Select the left side of Iff,
      -- then the set argument of Set.Finite. Slot 1 is captured as a dictionary.
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SupportClassifier

namespace BinaryClassifier

noncomputable section

private abbrev Parameters := Σ S : Type u, Semigroup S

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => p.1) (fun _ => Bool)

private def observe (_ : Unit) (p : Parameters.{u}) (x : p.1) : Bool :=
  @decide (Infinite (@BinaryFiber p.1 p.2 x)) (Classical.propDecidable _)

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S],
    (∃ x : S, r.readout () ⟨S, s⟩ x = true) ↔
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : S, Infinite (Rep univ n x)

private theorem bridge : (type_of% (@exists_infinite_binaryFiber_iff_eventually.{u})) ↔
    arena.{u}.Law actual := by
  simp only [arena, actual, realize, observe, decide_eq_true_eq]

private local instance (priority := high) constantZeroSemigroup : Semigroup Sample.{u} where
  mul _ _ := sampleZero
  mul_assoc _ _ _ := rfl

private theorem infinite_zero_fiber : Infinite (BinaryFiber sampleZero.{u}) :=
  Infinite.of_injective (fun k : ℕ => (⟨(sampleZero, ⟨k⟩), rfl⟩ : BinaryFiber sampleZero.{u}))
    (fun _ _ h => congrArg (fun p : BinaryFiber sampleZero.{u} => p.val.2.down) h)

private theorem not_infinite_one_fiber : ¬ Infinite (BinaryFiber sampleOne.{u}) := by
  apply not_infinite_iff_finite.mpr
  refine Finite.of_injective (fun _ : BinaryFiber sampleOne.{u} => ()) ?_
  intro p _ _
  exact (sample_zero_ne_one p.property).elim

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have eventual :=
    (@exists_infinite_binaryFiber_iff_eventually.{u} Sample.{u} constantZeroSemigroup).mp
      ⟨sampleZero, infinite_zero_fiber⟩
  obtain ⟨x, hx⟩ := (@law Sample.{u} constantZeroSemigroup).mpr eventual
  change false = true at hx
  cases hx

def family : Registration arena.{u}
    (type_of% (@exists_infinite_binaryFiber_iff_eventually.{u})) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exists_infinite_binaryFiber_iff_eventually.{u}), rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨Sample.{u}, constantZeroSemigroup⟩, sampleZero.{u}, sampleOne.{u}, ?_⟩
    change @decide (Infinite (BinaryFiber sampleZero.{u})) (Classical.propDecidable _) ≠
      @decide (Infinite (BinaryFiber sampleOne.{u})) (Classical.propDecidable _)
    simp [infinite_zero_fiber, not_infinite_one_fiber]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_infinite_binaryFiber_iff_eventually.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.exists_infinite_binaryFiber_iff_eventually.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.BinaryClassifier.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- Enter S and its instance, then the left side of Iff and the Exists predicate.
      -- Reify Infinite (BinaryFiber x), abstracting its target operand x.
      path := #["body", "body", "fn", "arg", "arg", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end BinaryClassifier

section
noncomputable section

private local instance (priority := high) evalRightZero : Semigroup Sample.{u} where
  mul _ b := b
  mul_assoc _ _ _ := rfl

namespace OrderedProdZero

private abbrev Parameters := Σ S : Type u, Semigroup S

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u}
    (fun p => Fin 1 → p.1) (fun p => p.1)

private def observe (_ : Unit) (p : Parameters.{u}) (v : Fin 1 → p.1) : p.1 :=
  @orderedProd p.1 p.2 0 v

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

-- Choose a different output when one exists, leaving singleton fibers intact.
private def perturb {S : Type u} (x : S) : S := by
  classical
  exact if h : ∃ y, y ≠ x then Classical.choose h else x

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ v => perturb (v 0)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S] (v : Fin 1 → S),
    r.readout () ⟨S, s⟩ v = v 0

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have eq := @law Sample.{u} evalRightZero (fun _ => sampleZero.{u})
  change perturb sampleZero.{u} = sampleZero.{u} at eq
  have hex : ∃ y : Sample.{u}, y ≠ sampleZero.{u} :=
    ⟨sampleOne, Ne.symm sample_zero_ne_one⟩
  unfold perturb at eq
  rw [dif_pos hex] at eq
  exact Classical.choose_spec hex eq

def family : Registration arena.{u} (type_of% (@orderedProd_zero.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orderedProd_zero.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨Sample.{u}, evalRightZero⟩,
      (fun _ => sampleZero.{u}), (fun _ => sampleOne.{u}), ?_⟩
    change orderedProd 0 (fun _ => sampleZero.{u}) ≠ orderedProd 0 (fun _ => sampleOne.{u})
    simpa only [orderedProd_zero] using sample_zero_ne_one.{u}

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedProd_zero.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.orderedProd_zero.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.OrderedProdZero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0]
    readouts := #[{
      -- S, instance, v; select the left operand of Eq.
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderedProdZero

namespace OrderedProdCons

private abbrev Parameters := Σ S : Type u, Σ _ : Semigroup S, Σ _ : ℕ, S

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u}
    (fun p => Fin (p.2.2.1 + 1) → p.1) (fun p => p.1)

private def observe (_ : Unit) (p : Parameters.{u})
    (v : Fin (p.2.2.1 + 1) → p.1) : p.1 :=
  @orderedProd p.1 p.2.1 p.2.2.1 v

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

-- A whole-family intervention replacing the tail product by the head.
private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2.2.2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S] (n : ℕ) (a : S)
    (v : Fin (n + 1) → S),
    orderedProd (n + 1) (Fin.cons a v) = a * r.readout () ⟨S, s, n, a⟩ v

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  have eq := @law Sample.{u} evalRightZero 0 sampleOne.{u} (fun _ => sampleZero.{u})
  change orderedProd 1 (Fin.cons sampleOne.{u} (fun _ => sampleZero.{u})) =
    sampleOne.{u} * sampleOne.{u} at eq
  rw [orderedProd_cons, orderedProd_zero] at eq
  exact sample_zero_ne_one.{u} eq

def family : Registration arena.{u} (type_of% (@orderedProd_cons.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@orderedProd_cons.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨Sample.{u}, evalRightZero, 0, sampleOne.{u}⟩,
      (fun _ => sampleZero.{u}), (fun _ => sampleOne.{u}), ?_⟩
    change orderedProd 0 (fun _ => sampleZero.{u}) ≠ orderedProd 0 (fun _ => sampleOne.{u})
    simpa only [orderedProd_zero] using sample_zero_ne_one.{u}

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedProd_cons.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.orderedProd_cons.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.OrderedProdCons.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      -- S, instance, n, a, v; select orderedProd n v on the right of Eq.
      path := #["body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrderedProdCons


end
end

private theorem sample_mem_hfold_singleton (x : Sample.{u}) :
    x ∈ hfold ({x} : Set Sample.{u}) 0 :=
  ⟨⟨fun _ => x, fun _ => mem_singleton x, rfl⟩⟩

namespace MinimalSupportMembership

private abbrev Parameters := Σ S : Type u, Σ _ : Semigroup S, Σ _ : Set S, ℕ

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u} (fun p => p.1)
    (fun p => Set (Finset p.1))

private def observe (_ : Unit) (p : Parameters.{u}) (x : p.1) : Set (Finset p.1) :=
  @minimalSupports p.1 p.2.1 p.2.2.2 x

private def actual : Realization signature.{u} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S] {A : Set S} {n : ℕ} {x : S},
    x ∈ hfold A n ↔ ∃ F ∈ r.readout () ⟨S, s, A, n⟩ x, (F : Set S) ⊆ A

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  obtain ⟨F, hF, _⟩ := (@law Sample.{u} sampleSemigroup {sampleZero} 0 sampleZero).mp
    (sample_mem_hfold_singleton sampleZero)
  exact hF

def family : Registration arena.{u} (type_of% (@mem_hfold_iff_exists_minimalSupport.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_hfold_iff_exists_minimalSupport.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    obtain ⟨⟨S, s, n⟩, x, y, h⟩ := SupportClassifier.family.{u}.dependence ()
    exact ⟨⟨S, s, ∅, n⟩, x, y, h⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_hfold_iff_exists_minimalSupport.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.mem_hfold_iff_exists_minimalSupport.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.MinimalSupportMembership.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      -- Enter the right side of Iff, then the existential and its membership test.
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MinimalSupportMembership

namespace MinimalSupportCard

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {S : Type u} [s : Semigroup S] {n : ℕ} {x : S} {F : Finset S},
    F ∈ r.readout () ⟨S, s, n⟩ x → F.card ≤ n + 1

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro law
  have bound := @law Sample.{u} sampleSemigroup 0 sampleZero.{u}
    {sampleZero.{u}, sampleOne.{u}} (mem_univ _)
  simpa [sample_zero_ne_one] using bound

def family : Registration arena.{u} (type_of% (@minimalSupport_card_le.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@minimalSupport_card_le.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := SupportClassifier.family.{u}.dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@minimalSupport_card_le.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.minimalSupport_card_le.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.MinimalSupportCard.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      -- The support family occurs in the domain of the hypothesis hF.
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MinimalSupportCard

namespace DirectedIntersection

universe v

private abbrev Parameters := Σ S : Type u, Σ _ : Semigroup S, Σ _ : Type v, ℕ

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Parameters.{u,v}
    (fun p => p.2.2.1 → Set p.1) (fun p => Set p.1)

private def observe (_ : Unit) (p : Parameters.{u,v}) (A : p.2.2.1 → Set p.1) : Set p.1 :=
  @hfold p.1 p.2.1 (⋂ j, A j) p.2.2.2

private def actual : Realization signature.{u,v} :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u,v}
  Law r := ∀ {S : Type u} [s : Semigroup S] {ι : Type v} [Preorder ι]
    [IsDirectedOrder ι] [Nonempty ι] {n : ℕ} {x : S} {A : ι → Set S},
    Antitone A → (minimalSupports n x).Finite →
      (x ∈ r.readout () ⟨S, s, ι, n⟩ A ↔ ∀ j, x ∈ hfold (A j) n)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro law
  have finite : (minimalSupports 0 sampleZero.{u}).Finite := by
    rw [sample_minimalSupports]
    exact finite_singleton _
  have eq := @law Sample.{u} sampleSemigroup (ULift.{v} ℕ) _ _ _ 0 sampleZero.{u}
    (fun _ => {sampleZero.{u}}) (fun _ _ _ => le_rfl) finite
  exact eq.mpr (fun _ => sample_mem_hfold_singleton sampleZero.{u})

def family : Registration arena.{u,v} (type_of% (@mem_hfold_iInter_of_finite_minimalSupports.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_hfold_iInter_of_finite_minimalSupports.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨Sample.{u}, sampleSemigroup, ULift.{v} ℕ, 0⟩,
      (fun _ => {sampleZero.{u}}), (fun _ => ∅), ?_⟩
    change hfold (⋂ _ : ULift.{v} ℕ, ({sampleZero.{u}} : Set Sample.{u})) 0 ≠
      hfold (⋂ _ : ULift.{v} ℕ, (∅ : Set Sample.{u})) 0
    simp only [iInter_const]
    intro eq
    have hx : sampleZero.{u} ∈ hfold (∅ : Set Sample.{u}) 0 :=
      eq ▸ sample_mem_hfold_singleton sampleZero.{u}
    obtain ⟨⟨_, hv, _⟩⟩ := hx
    exact hv 0

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_hfold_iInter_of_finite_minimalSupports.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.GroupWords.NathansonProblem10.mem_hfold_iInter_of_finite_minimalSupports.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10.DirectedIntersection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupWords.NathansonProblem10
    definition := none
    coordinates := #[0, 2, 6]
    readouts := #[{
      -- Select the product set on the left of Iff, with the family A as state.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DirectedIntersection

end Reg.D5.S3.Combinatorics.GroupWords.NathansonProblem10
