import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! The scalar read by the idempotent-weighted action. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints

open LeanInformationAudit
open Finset
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.CayleyDigraph.Subdivision (Vertex)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
  (actionLinear actionLinear_apply tagPhase)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
  (mapParameters mapParameters_tagPhase)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
  (Coordinates pairedPerm)
open scoped BigOperators

universe k s q

noncomputable section

set_option linter.checkUnivs false in
abbrev Inputs :=
  Σ (S : Type s) (Q : Type q) (_ : CommRing S) (_ : ℕ), Fintype Q

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{s,q}
    (fun ⟨S, Q, r, m, n⟩ => letI := r; letI := n; PointData Q S m)
    (fun p => p.1)

private def actual : Realization signature.{s,q} :=
  realize signature (fun _ ⟨_, _, r, _, n⟩ a =>
    letI := r; letI := n; a.scalar.val.val) (fun e => nomatch e)

private def rejected : Realization signature.{s,q} :=
  realize signature (fun _ ⟨_, _, r, _, _⟩ _ => letI := r; 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{s,q}
  Law L := ∀ {K : Type k} {S : Type s} {Q : Type q} [Field K] [r : CommRing S] [Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (φ : K →+* S) (hm : 2 ≤ m)
    (hcode : Function.Injective code) [Fintype (Vertex code)] [DecidableEq (Vertex code)]
    [n : Fintype Q] (a : PointData Q S m) (x : Coordinates S (Vertex code))
    (i : Vertex code ⊕ Vertex code),
    (pointsEquiv c φ hm hcode a).val x i =
      L.readout () ⟨S, Q, r, m, n⟩ a * ∑ p, a.quotient.val p *
        actionLinear (mapParameters φ (normalizedParameters c p)) x i

private abbrev SampleK := ULift.{k} ℚ
private abbrev SampleS := ULift.{s} ℚ
private abbrev SampleQ := PUnit.{q + 1}

private def sampleCode (t : Option SampleQ.{q}) : ℕ := if t.isSome then 1 else 0

private theorem sampleCode_injective : Function.Injective sampleCode.{q} := by
  rintro (_ | a) (_ | b) h <;> simp [sampleCode] at h ⊢

private def sampleCocycle : Cocycle SampleK.{k} SampleQ.{q} 3 :=
  ⟨fun _ _ => 1, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private def sampleMap : SampleK.{k} →+* SampleS.{s} :=
  ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom

private def samplePoint (z : rootsOfUnity 2 SampleS.{s}) : PointData SampleQ.{q} SampleS.{s} 3 :=
  ⟨⟨fun _ => 1, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun _ _ h => (h (Subsingleton.elim _ _)).elim, by simp⟩⟩, z⟩

private theorem rejectedLaw : ¬ arena.{k,s,q}.Law rejected := by
  classical
  intro h
  let _ := Fintype.ofFinite (Vertex sampleCode.{q})
  let i : Vertex sampleCode.{q} ⊕ Vertex sampleCode.{q} := .inl (.core 1)
  have he := h (K := SampleK.{k}) (S := SampleS.{s}) (Q := SampleQ.{q})
    (m := 3) (code := sampleCode) sampleCocycle.{k,q} sampleMap.{k,s} (by decide : 2 ≤ 3)
    sampleCode_injective (samplePoint 1) (fun _ => 1) i
  rw [points_apply] at he
  let p := mapParameters sampleMap.{k,s}
    (normalizedParameters sampleCocycle.{k,q} (code := sampleCode) 1)
  have haction := actionLinear_apply p (fun _ => 1) i
  change actionLinear p (fun _ => 1) i = ((tagPhase p (.inl (.core 1))).val : SampleS.{s}) * 1
    at haction
  rw [mapParameters_tagPhase, mul_one] at haction
  change actionLinear p (fun _ => 1) i =
    sampleMap.{k,s}
      ((normalizedParameters sampleCocycle.{k,q} (code := sampleCode) 1).phase (.core 1)).val.val
    at haction
  rw [normalizedParameters_root, Subgroup.coe_one, Units.val_one, map_one] at haction
  change (1 : SampleS.{s}) * (∑ p : SampleQ.{q}, 1 *
      actionLinear (mapParameters sampleMap (normalizedParameters sampleCocycle p)) (fun _ => 1) i)
    = 0 * _ at he
  have hdefault : (default : SampleQ.{q}) = 1 := Subsingleton.elim _ _
  simp only [Fintype.sum_unique, hdefault, one_mul, zero_mul] at he
  change actionLinear p (fun _ => 1) i = 0 at he
  rw [haction] at he
  exact one_ne_zero he

private def negativeRoot : rootsOfUnity 2 SampleS.{s} :=
  rootsOfUnity.mkOfPowEq (-1 : SampleS.{s}) (neg_one_pow_two (R := SampleS.{s}))

def evidence : Registration arena.{k,s,q} (type_of% @points_apply.{k,s,q}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@points_apply.{k,s,q}, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := by
    intro _
    refine ⟨⟨SampleS, SampleQ, inferInstance, 3, inferInstance⟩,
      samplePoint negativeRoot, samplePoint 1, ?_⟩
    intro h
    exact (by decide : (-1 : ℚ) ≠ 1) (congrArg ULift.down h)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@points_apply.{k,s,q}) (Realization signature.{s,q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints.points_apply |>.str
      "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,s,q}⟩
  objectArena := .source ⟨arena.{k,s,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,s,q} ⟨evidence.{k,s,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
    definition := none
    coordinates := #[1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

section Multiplication

set_option linter.checkUnivs false in
abbrev productSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{s,q}
    (fun ⟨S, Q, r, m, n⟩ => letI := r; letI := n; PointData Q S m)
    (fun ⟨S, Q, r, m, n⟩ => letI := r; letI := n; PointData Q S m)

private def productActual : Realization productSignature.{s,q} :=
  realize productSignature (fun _ _ x => x) (fun e => nomatch e)

private def productRejected : Realization productSignature.{s,q} :=
  realize productSignature (fun _ ⟨_, _, r, _, _⟩ x =>
    letI := r; ⟨x.quotient, 1⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev productArena : Arena where
  signature := productSignature.{s,q}
  Law L := ∀ {K : Type k} {S : Type s} {Q : Type q} [Field K] [r : CommRing S] [Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (φ : K →+* S) (hm : 2 ≤ m)
    (hcode : Function.Injective code) [Fintype (Vertex code)] [DecidableEq (Vertex code)]
    [n : Fintype Q] (a b : PointData Q S m),
    letI := pointsGroup c φ hm hcode
    a * b = twistedMul c φ hm a (L.readout () ⟨S, Q, r, m, n⟩ b)

private theorem samplePoints_ne :
    samplePoint.{s,q} negativeRoot ≠ samplePoint 1 := by
  intro h
  have he := congrArg (fun a : PointData SampleQ.{q} SampleS.{s} 3 => a.scalar.val.val.down) h
  exact (by decide : (-1 : ℚ) ≠ 1) he

private theorem rejectedProductLaw : ¬ productArena.{k,s,q}.Law productRejected := by
  classical
  intro h
  let _ := Fintype.ofFinite (Vertex sampleCode.{q})
  let hm : 2 ≤ 3 := by decide
  let _ := pointsGroup sampleCocycle.{k,q} sampleMap.{k,s} hm sampleCode_injective
  let a : PointData SampleQ.{q} SampleS.{s} 3 := 1
  have he := h (K := SampleK.{k}) (S := SampleS.{s}) (Q := SampleQ.{q})
    (m := 3) (code := sampleCode) sampleCocycle sampleMap hm sampleCode_injective
    a (samplePoint negativeRoot)
  change a * samplePoint negativeRoot = twistedMul sampleCocycle.{k,q} sampleMap hm a
    (samplePoint 1) at he
  rw [← points_mul sampleCocycle sampleMap hm sampleCode_injective] at he
  exact samplePoints_ne (mul_left_cancel he)

def productEvidence : Registration productArena.{k,s,q} (type_of% @points_mul.{k,s,q}) where
  actual := productActual
  bridge := Iff.rfl
  variation := ⟨@points_mul.{k,s,q}, productRejected, rejectedProductLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedProductLaw
  dependence := fun _ => ⟨⟨SampleS, SampleQ, inferInstance, 3, inferInstance⟩,
    samplePoint negativeRoot, samplePoint 1, samplePoints_ne⟩

def productRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@points_mul.{k,s,q}) (Realization productSignature.{s,q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints.points_mul |>.str
      "__information_unit"
  realizationName := ``productEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨productArena.{k,s,q}⟩
  objectArena := .source ⟨productArena.{k,s,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source productArena.{k,s,q} ⟨productEvidence.{k,s,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productSignature productActual.readout productActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
    definition := none
    coordinates := #[1, 2, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 16
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Multiplication

section Corner

open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial
  (cornerProjection permutationIdempotent)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
  (monomial automorphismMatrix)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra (product)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Aut)

abbrev CornerInputs := Σ (Q : Type q), Option Q → ℕ

abbrev cornerSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature CornerInputs.{q}
    (fun ⟨_, code⟩ => Equiv.Perm (Vertex code ⊕ Vertex code))
    (fun ⟨_, code⟩ => Equiv.Perm (Vertex code ⊕ Vertex code))

private def cornerActual : Realization cornerSignature.{q} :=
  realize cornerSignature (fun _ _ p => p) (fun e => nomatch e)

private def cornerRejected : Realization cornerSignature.{q} :=
  realize cornerSignature (fun _ _ _ => Equiv.sumComm _ _) (fun e => nomatch e)

abbrev cornerArena : Arena where
  signature := cornerSignature.{q}
  Law L := ∀ {K : Type k} {S : Type s} {Q : Type q} [Field K] [CommRing S] [Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (φ : K →+* S) (hm : 2 ≤ m)
    (hcode : Function.Injective code) [Fintype (Vertex code)] [DecidableEq (Vertex code)]
    (a : Aut (product (fun v u => φ (weight c (code := code) v u)) m))
    (p : Equiv.Perm (Vertex code ⊕ Vertex code))
    (_hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0),
    let P := (monomial hm a).partition
    let π := cornerProjection P p
    ∃! d : Q × rootsOfUnity (m - 1) (P.idem p).Corner,
      L.readout () ⟨Q, code⟩ p = row hcode d.1 ∧
      ∀ x i, π (a.val x i) = d.2.val.val *
        π (actionLinear (mapParameters φ (normalizedParameters c d.1)) x i)

private theorem swap_ne_row {Q : Type q} [Group Q] {code : Option Q → ℕ}
    (hcode : Function.Injective code) (a : Q) :
    Equiv.sumComm (Vertex code) (Vertex code) ≠ row hcode a := by
  intro h
  have he := congrArg (fun p : Equiv.Perm (Vertex code ⊕ Vertex code) => p.symm (.inl (.core 1))) h
  change Sum.inr (Vertex.core (code := code) 1) = Sum.inl (Vertex.core (a * 1)) at he
  cases he

private theorem rejectedCornerLaw : ¬ cornerArena.{k,s,q}.Law cornerRejected := by
  classical
  intro h
  let _ := Fintype.ofFinite (Vertex sampleCode.{q})
  let μ := product (fun v u => sampleMap.{k,s} (weight sampleCocycle.{k,q} (code := sampleCode) v u)) 3
  let a : Aut μ := 1
  let hm : 2 ≤ 3 := by decide
  obtain ⟨p, hp⟩ : ∃ p, permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0 := by
    by_contra! hz
    have he := (monomial hm a).partition.complete
    simp [hz] at he
  obtain ⟨d, hd, _⟩ := h (K := SampleK.{k}) (S := SampleS.{s}) (Q := SampleQ.{q})
    sampleCocycle sampleMap hm sampleCode_injective a p hp
  exact swap_ne_row sampleCode_injective d.1 hd.1

def cornerEvidence : Registration cornerArena.{k,s,q} (type_of% @corner_lift.{k,s,q}) where
  actual := cornerActual
  bridge := Iff.rfl
  variation := ⟨@corner_lift.{k,s,q}, cornerRejected, rejectedCornerLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedCornerLaw
  dependence := by
    intro _
    refine ⟨⟨SampleQ, sampleCode⟩, Equiv.sumComm _ _, 1, ?_⟩
    intro h
    have he := congrArg (fun (p : Equiv.Perm (Vertex sampleCode.{q} ⊕ Vertex sampleCode.{q})) =>
      p (.inl (.core 1))) h
    change Sum.inr (Vertex.core (code := sampleCode) 1) = Sum.inl (Vertex.core 1) at he
    cases he

def cornerRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@corner_lift.{k,s,q}) (Realization cornerSignature.{q}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints.corner_lift |>.str
      "__information_unit"
  realizationName := ``cornerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cornerArena.{k,s,q}⟩
  objectArena := .source ⟨cornerArena.{k,s,q}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cornerArena.{k,s,q} ⟨cornerEvidence.{k,s,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cornerSignature cornerActual.readout cornerActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
    definition := none
    coordinates := #[2, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Corner

section Transport

open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra (product)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Aut)

universe t

set_option linter.checkUnivs false in
abbrev TransportInputs :=
  Σ (S : Type s) (Q : Type q) (a : CommRing S) (_ : Option Q → ℕ)
    (T : Type t) (b : CommRing T), letI := a; letI := b; S →+* T

set_option linter.checkUnivs false in
abbrev transportSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature TransportInputs.{s,q,t}
    (fun ⟨S, _, _, code, _, _, _⟩ => Coordinates S (Vertex code))
    (fun ⟨_, _, _, code, T, _, _⟩ => Coordinates T (Vertex code))

private def transportActual : Realization transportSignature.{s,q,t} :=
  realize transportSignature (fun _ ⟨_, _, a, _, _, b, f⟩ x =>
    letI := a; letI := b; f ∘ x) (fun e => nomatch e)

private def transportRejected : Realization transportSignature.{s,q,t} :=
  realize transportSignature (fun _ ⟨_, _, _, _, _, b, _⟩ _ =>
    letI := b; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev naturalArena : Arena where
  signature := transportSignature.{s,q,t}
  Law L := ∀ {K : Type k} {S : Type s} {Q : Type q} [Field K] [a : CommRing S] [Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (φ : K →+* S) (hm : 2 ≤ m)
    (hcode : Function.Injective code) [Fintype (Vertex code)] [DecidableEq (Vertex code)]
    [Fintype Q] {T : Type t} [b : CommRing T] (f : S →+* T)
    (p : PointData Q S m) (x : Coordinates S (Vertex code)) (i : Vertex code ⊕ Vertex code),
    f ((pointsEquiv c φ hm hcode p).val x i) =
      (pointsEquiv c (f.comp φ) hm hcode (mapPointData f p)).val
        (L.readout () ⟨S, Q, a, code, T, b, f⟩ x) i

set_option linter.checkUnivs false in
abbrev baseChangeArena : Arena where
  signature := transportSignature.{s,q,t}
  Law L := ∀ {K : Type k} {S : Type s} {Q : Type q} [Field K] [a : CommRing S] [Group Q]
    {m : ℕ} {code : Option Q → ℕ} (c : Cocycle K Q m) (φ : K →+* S) (hm : 2 ≤ m)
    (hcode : Function.Injective code) [Fintype (Vertex code)] [DecidableEq (Vertex code)]
    [Fintype Q] {T : Type t} [b : CommRing T] (f : S →+* T)
    (p : Aut (product (fun v u => φ (weight c (code := code) v u)) m))
    (x : Coordinates S (Vertex code)) (i : Vertex code ⊕ Vertex code),
    (baseChange c φ hm hcode f p).val (L.readout () ⟨S, Q, a, code, T, b, f⟩ x) i =
      f (p.val x i)

private theorem rejectedNaturalLaw : ¬ naturalArena.{k,s,q,t}.Law transportRejected := by
  classical
  intro h
  let _ := Fintype.ofFinite (Vertex sampleCode.{q})
  let hm : 2 ≤ 3 := by decide
  let a := pointsEquiv sampleCocycle.{k,q} sampleMap.{k,s} hm sampleCode_injective (samplePoint 1)
  let b := pointsEquiv sampleCocycle.{k,q} (sampleMap.{s,t}.comp sampleMap.{k,s})
    hm sampleCode_injective (mapPointData sampleMap.{s,t} (samplePoint 1))
  have hz : a.val (fun _ => 1) = 0 := by
    funext i
    have hi := h (K := SampleK.{k}) (S := SampleS.{s}) (Q := SampleQ.{q})
      (T := SampleS.{t}) sampleCocycle sampleMap hm sampleCode_injective sampleMap
      (samplePoint 1) (fun _ => 1) i
    change sampleMap.{s,t} (a.val (fun _ => 1) i) = b.val 0 i at hi
    rw [map_zero] at hi
    exact sampleMap.{s,t}.injective (hi.trans (map_zero sampleMap.{s,t}).symm)
  exact one_ne_zero (congr_fun (a.val.injective (hz.trans (map_zero a.val).symm)) (.inl (.core 1)))

private theorem rejectedBaseChangeLaw : ¬ baseChangeArena.{k,s,q,t}.Law transportRejected := by
  classical
  intro h
  let _ := Fintype.ofFinite (Vertex sampleCode.{q})
  let μ := product (fun v u => sampleMap.{k,s} (weight sampleCocycle.{k,q} (code := sampleCode) v u)) 3
  let a : Aut μ := 1
  let hm : 2 ≤ 3 := by decide
  have he := h (K := SampleK.{k}) (S := SampleS.{s}) (Q := SampleQ.{q})
    (T := SampleS.{t}) sampleCocycle sampleMap hm sampleCode_injective sampleMap
    a (fun _ => 1) (.inl (.core 1))
  change (baseChange sampleCocycle sampleMap hm sampleCode_injective sampleMap.{s,t} a).val 0
    (.inl (.core 1)) = sampleMap.{s,t} 1 at he
  rw [map_zero, map_one] at he
  exact zero_ne_one he

private theorem transportDependence :
    ObservationalDependence transportSignature.{s,q,t} transportActual.{s,q,t} := by
  intro _
  refine ⟨⟨SampleS, SampleQ, inferInstance, sampleCode, SampleS, inferInstance, sampleMap⟩,
    (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  have he := congr_fun h (.inl (.core 1))
  change sampleMap.{s,t} 0 = sampleMap.{s,t} 1 at he
  rw [map_zero, map_one] at he
  exact zero_ne_one he

def naturalEvidence : Registration naturalArena.{k,s,q,t} (type_of% @points_natural.{k,s,q,t}) where
  actual := transportActual
  bridge := Iff.rfl
  variation := ⟨@points_natural.{k,s,q,t}, transportRejected, rejectedNaturalLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedNaturalLaw
  dependence := transportDependence

def baseChangeEvidence : Registration baseChangeArena.{k,s,q,t}
    (type_of% @baseChange_apply.{k,s,q,t}) where
  actual := transportActual
  bridge := Iff.rfl
  variation := ⟨@baseChange_apply.{k,s,q,t}, transportRejected, rejectedBaseChangeLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedBaseChangeLaw
  dependence := transportDependence

def naturalRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@points_natural.{k,s,q,t}) (Realization transportSignature.{s,q,t}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints.points_natural |>.str
      "__information_unit"
  realizationName := ``naturalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨naturalArena.{k,s,q,t}⟩
  objectArena := .source ⟨naturalArena.{k,s,q,t}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source naturalArena.{k,s,q,t} ⟨naturalEvidence.{k,s,q,t}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transportSignature transportActual.readout transportActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
    definition := none
    coordinates := #[1, 2, 7, 15, 17]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "arg", "fn", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def baseChangeRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@baseChange_apply.{k,s,q,t}) (Realization transportSignature.{s,q,t}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints.baseChange_apply |>.str
      "__information_unit"
  realizationName := ``baseChangeEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨baseChangeArena.{k,s,q,t}⟩
  objectArena := .source ⟨baseChangeArena.{k,s,q,t}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source baseChangeArena.{k,s,q,t} ⟨baseChangeEvidence.{k,s,q,t}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transportSignature transportActual.readout transportActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
    definition := none
    coordinates := #[1, 2, 7, 15, 17]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Transport

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
