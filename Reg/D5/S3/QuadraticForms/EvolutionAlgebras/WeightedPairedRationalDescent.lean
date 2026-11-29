import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! The graph permutation observed in a normalized field lift. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra (GraphAut)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra (pairedPerm)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Aut rowPerm)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial
  (cornerProjection permutationIdempotent)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
  (mapParameters mapParameters_tagPhase monomial automorphismMatrix)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent

universe k s v

noncomputable section

set_option linter.checkUnivs false in
abbrev Inputs := Σ (K : Type k) (V : Type v) (_ : Field K) (_ : V → V → Prop)
  (_ : V → V → K), ℕ

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,v}
    (fun ⟨_, _, F, E, w, m⟩ =>
      letI := F
      Parameters E w m) (fun p => GraphAut p.2.2.2.1)

def actual : Realization signature.{k,v} :=
  realize signature (fun _ p t =>
    letI := p.2.2.1
    t.perm) (fun e => nomatch e)

def rejected : Realization signature.{k,v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{k,v}
  Law A := ∀ {K : Type k} {S : Type s} {V : Type v} [Field K] [CommRing S]
    {E : V → V → Prop} {w : V → V → K} {m : ℕ} [Nontrivial S] (φ : K →+* S)
    (v₀ : V) (_hc : ∀ v, Relation.EqvGen E v₀ v)
    (_hw : ∀ v u, E v u → w v u ≠ 0) (t : Parameters E (fun v u => φ (w v u)) m),
    ∃! s : Parameters E w m, A.readout () ⟨K, V, inferInstance, E, w, m⟩ s = t.perm ∧
      s.phase v₀ = 1 ∧ ∀ v, t.phase v = t.phase v₀ * (mapParameters φ s).phase v

private abbrev F := ULift.{k} ℚ
private abbrev Vertex := ULift.{v} Bool

private def weights (i j : Vertex.{v}) : F.{k} := if i = j then 0 else 1

private def swap : GraphAut ((· ≠ ·) : Vertex.{v} → Vertex.{v} → Prop) :=
  ⟨Equiv.swap ⟨false⟩ ⟨true⟩, fun _ _ => (Equiv.swap _ _).injective.ne_iff⟩

private def lift (σ : GraphAut ((· ≠ ·) : Vertex.{v} → Vertex.{v} → Prop)) :
    Parameters (· ≠ ·) weights.{k,v} 2 :=
  ⟨σ, fun _ => 1, fun i j => by
    change weights i j * 1 = 1 * weights (σ.val i) (σ.val j)
    simp [weights, σ.val.apply_eq_iff_eq]⟩

private theorem swap_ne_one : swap.{v} ≠ 1 := by
  intro h
  have he := congrArg (fun σ : GraphAut ((· ≠ ·) : Vertex.{v} → Vertex.{v} → Prop) =>
    (σ.val ⟨false⟩).down) h
  simp [swap, Equiv.swap_apply_left] at he

private theorem rejectedLaw : ¬ arena.{k,s,v}.Law rejected := by
  intro h
  let φ : F.{k} →+* ULift.{s} ℚ :=
    ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom
  have reach (i : Vertex.{v}) : Relation.EqvGen (· ≠ ·) ⟨false⟩ i := by
    by_cases hi : (⟨false⟩ : Vertex.{v}) = i
    · subst i
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hi
  have support (i j : Vertex.{v}) (hij : i ≠ j) : weights.{k,v} i j ≠ 0 := by
    simp [weights, hij]
  obtain ⟨_, hs, _⟩ := h φ (⟨false⟩ : Vertex.{v}) reach support (mapParameters φ (lift swap))
  exact swap_ne_one hs.1.symm

def evidence : Registration arena.{k,s,v} (type_of% @normalized_lift_descends.{k,s,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_lift_descends.{k,s,v}, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := fun _ =>
    ⟨⟨F, Vertex, inferInstance, (· ≠ ·), weights, 2⟩, lift swap, lift 1, swap_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@normalized_lift_descends.{k,s,v}) (Realization signature.{k,v}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent.normalized_lift_descends.__information_unit
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{k,s,v}⟩
  objectArena := .source ⟨arena.{k,s,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{k,s,v} ⟨evidence.{k,s,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent
    definition := none
    coordinates := #[0, 2, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


abbrev cornerArena : Arena where
  signature := signature.{k,v}
  Law A := ∀ {K : Type k} {S : Type s} {V : Type v} [Field K] [CommRing S]
    {E : V → V → Prop} {w : V → V → K} {m : ℕ} [Fintype V] [DecidableEq V]
    (φ : K →+* S) (hm : 2 ≤ m) (_hE : ∀ v, ¬ E v v) (_hw : ∀ v u, w v u ≠ 0 ↔ E v u)
    (v₀ : V) (_hc : ∀ v, Relation.EqvGen E v₀ v)
    (a : Aut (product (fun v u => φ (w v u)) m)) (p : Equiv.Perm (V ⊕ V))
    (_hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0),
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    let C := (h.partition.idem p).Corner
    ∃! data : Parameters E w m × rootsOfUnity (m - 1) C,
      data.1.phase v₀ = 1 ∧ p = rowPerm E (A.readout () ⟨K, V, inferInstance, E, w, m⟩ data.1) ∧
      ∀ x i, proj (a.val x i) =
        (data.2.val : C) * proj (actionLinear (mapParameters φ data.1) x i)

private theorem cornerRejected : ¬ cornerArena.{k,s,v}.Law rejected := by
  classical
  intro h
  let φ : F.{k} →+* ULift.{s} ℚ :=
    ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom
  have reach (i : Vertex.{v}) : Relation.EqvGen (· ≠ ·) ⟨false⟩ i := by
    by_cases hi : (⟨false⟩ : Vertex.{v}) = i
    · subst i
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hi
  have support (i j : Vertex.{v}) : weights.{k,v} i j ≠ 0 ↔ i ≠ j := by
    by_cases hij : i = j <;> simp [weights, hij]
  let t := mapParameters φ (lift swap)
  let a := actionAut (by decide : 0 < 2) t
  let mon := monomial (by decide : 2 ≤ 2) a
  obtain ⟨p, hp⟩ : ∃ p, permutationIdempotent (automorphismMatrix a)
      (automorphismMatrix a⁻¹) p ≠ 0 := by
    by_contra! hall
    have he := mon.partition.complete
    simp [hall] at he
  obtain ⟨_, hdata, _⟩ := h φ (by decide : 2 ≤ 2)
    (fun _ hi => hi rfl : ∀ i : Vertex.{v}, ¬ i ≠ i) support ⟨false⟩ reach a p hp
  have hpid : p = Equiv.refl (Vertex.{v} ⊕ Vertex.{v}) := by
    rw [show p = rowPerm (· ≠ ·) 1 from hdata.2.1]
    ext x
    cases x <;> rfl
  let j : Vertex.{v} ⊕ Vertex.{v} := .inl ⟨false⟩
  let i := pairedPerm t.perm.val j
  have hij : j ≠ i := by
    intro hj
    have he : (⟨false⟩ : Vertex.{v}) = swap.val ⟨false⟩ := Sum.inl.inj hj
    have hdown := congrArg ULift.down he
    simp [swap, Equiv.swap_apply_left] at hdown
  let proj := cornerProjection mon.partition p
  have hzero : proj (automorphismMatrix a i j) = 0 := by
    have hentry := mon.corner_entry p i j
    simpa [hpid, hij, proj] using hentry
  have hone : automorphismMatrix a i j = 1 := by
    rw [automorphismMatrix, LinearMap.toMatrix'_apply]
    change actionLinear t (Pi.single j 1) (pairedPerm t.perm.val j) = 1
    rw [actionLinear_apply, Pi.single_eq_same]
    simp only [mul_one]
    change ((tagPhase t (.inl ⟨false⟩)).val : ULift.{s} ℚ) = 1
    rw [mapParameters_tagPhase]
    exact map_one _
  rw [hone, map_one] at hzero
  exact hp (congrArg Subtype.val hzero)

def cornerEvidence : Registration cornerArena.{k,s,v} (type_of% @normalized_corner.{k,s,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_corner.{k,s,v}, rejected, cornerRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ cornerRejected
  dependence := evidence.{k,s,v}.dependence

def cornerRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@normalized_corner.{k,s,v}) (Realization signature.{k,v}) Type Unit where
  unitName :=
    `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent.normalized_corner.__information_unit
  realizationName := ``cornerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cornerArena.{k,s,v}⟩
  objectArena := .source ⟨cornerArena.{k,s,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cornerArena.{k,s,v} ⟨cornerEvidence.{k,s,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent
    definition := none
    coordinates := #[0, 2, 5, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent
