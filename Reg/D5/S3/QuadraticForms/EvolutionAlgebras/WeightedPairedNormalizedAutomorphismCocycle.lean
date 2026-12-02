import LeanInformationAuditInterface.Contract.Registration
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! The row permutation observed in the liftable label of a corner. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphEvolutionAlgebra
  (GraphAut pairedPerm)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints (Aut rowPerm)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.DiagonalRingMonomial
  (cornerProjection permutationIdempotent)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphEvolutionAlgebra
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints
  (mapParameters mapParameters_tagPhase monomial automorphismMatrix)
open _root_.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle

namespace Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle

universe k s v

noncomputable section

set_option linter.checkUnivs false in
abbrev Inputs := Σ (K : Type k) (V : Type v) (_ : V → V → Prop)
  (_ : V → V → K) (_ : ℕ), Field K

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,v}
    (fun ⟨_, _, E, w, m, F⟩ =>
      letI := F
      liftable E w m)
    (fun p => Equiv.Perm (p.2.1 ⊕ p.2.1))

def actual : Realization signature.{k,v} :=
  realize signature (fun _ ⟨_, _, E, _, _, _⟩ q => rowPerm E q.val) (fun e => nomatch e)

def rejected : Realization signature.{k,v} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{k,v}
  Law A := ∀ {K : Type k} {S : Type s} {V : Type v}
    {E : V → V → Prop} {w : V → V → K} {m : ℕ} [Field K] [CommRing S] (v₀ : V)
    (hc : ∀ v, Relation.EqvGen E v₀ v) (hw : ∀ v u, E v u → w v u ≠ 0)
    [Fintype V] [DecidableEq V] (φ : K →+* S) (hm : 2 ≤ m) (_hE : ∀ v, ¬ E v v)
    (_hweights : ∀ v u, w v u ≠ 0 ↔ E v u)
    (a : Aut (product (fun v u => φ (w v u)) m)) (p : Equiv.Perm (V ⊕ V))
    (_hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0),
    let h := monomial hm a
    let proj := cornerProjection h.partition p
    let C := (h.partition.idem p).Corner
    ∃! data : liftable E w m × rootsOfUnity (m - 1) C,
      p = A.readout () ⟨K, V, E, w, m, inferInstance⟩ data.1 ∧
      ∀ x i, proj (a.val x i) = (data.2.val : C) *
        proj (actionLinear (mapParameters φ (normalizedSection v₀ hc hw data.1)) x i)

private abbrev F := ULift.{k} ℚ
private abbrev Vertex := ULift.{v} Bool
private abbrev edges := ((· ≠ ·) : Vertex.{v} → Vertex.{v} → Prop)
private def weights (i j : Vertex.{v}) : F.{k} := if i = j then 0 else 1

private def swap : GraphAut edges.{v} :=
  ⟨Equiv.swap ⟨false⟩ ⟨true⟩, fun _ _ => (Equiv.swap _ _).injective.ne_iff⟩

private def lift (σ : GraphAut edges.{v}) : Parameters edges weights.{k,v} 2 :=
  ⟨σ, fun _ => 1, fun i j => by
    change weights i j * 1 = 1 * weights (σ.val i) (σ.val j)
    simp [weights, σ.val.apply_eq_iff_eq]⟩

private theorem swap_row_ne_one : rowPerm edges swap.{v} ≠ 1 := by
  intro h
  have he := congrArg (fun p : Equiv.Perm (Vertex.{v} ⊕ Vertex.{v}) =>
    p.symm (.inl ⟨false⟩)) h
  have hdown := congrArg ULift.down (Sum.inl.inj he)
  simp [swap, Equiv.swap_apply_left] at hdown

private theorem rejectedLaw : ¬ arena.{k,s,v}.Law rejected := by
  classical
  intro h
  let φ : F.{k} →+* ULift.{s} ℚ :=
    ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom
  have reach (i : Vertex.{v}) : Relation.EqvGen edges ⟨false⟩ i := by
    by_cases hi : (⟨false⟩ : Vertex.{v}) = i
    · subst i
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hi
  have support (i j : Vertex.{v}) : weights.{k,v} i j ≠ 0 ↔ edges i j := by
    by_cases hij : i = j <;> simp [edges, weights, hij]
  let t := mapParameters φ (lift swap)
  let a := actionAut (by decide : 0 < 2) t
  let mon := monomial (by decide : 2 ≤ 2) a
  obtain ⟨p, hp⟩ : ∃ p, permutationIdempotent (automorphismMatrix a)
      (automorphismMatrix a⁻¹) p ≠ 0 := by
    by_contra! hall
    have he := mon.partition.complete
    simp [hall] at he
  obtain ⟨_, hdata, _⟩ := h ⟨false⟩ reach (fun i j hij => (support i j).mpr hij)
    φ (by decide : 2 ≤ 2) (fun _ hi => hi rfl) support a p hp
  have hpid : p = 1 := hdata.1
  let j : Vertex.{v} ⊕ Vertex.{v} := .inl ⟨false⟩
  let i := pairedPerm t.perm.val j
  have hij : j ≠ i := by
    intro hj
    have he : (⟨false⟩ : Vertex.{v}) = swap.val ⟨false⟩ := Sum.inl.inj hj
    have hd := congrArg ULift.down he
    simp [swap, Equiv.swap_apply_left] at hd
  let proj := cornerProjection mon.partition p
  have hzero : proj (automorphismMatrix a i j) = 0 := by
    have hentry := mon.corner_entry p i j
    simpa [hpid, hij, proj] using hentry
  have hone : automorphismMatrix a i j = 1 := by
    rw [automorphismMatrix, LinearMap.toMatrix'_apply]
    change actionLinear t (Pi.single j 1) (pairedPerm t.perm.val j) = 1
    rw [actionLinear_apply, Pi.single_eq_same, mul_one, mapParameters_tagPhase]
    exact map_one _
  rw [hone, map_one] at hzero
  exact hp (congrArg Subtype.val hzero)

def evidence : Registration arena.{k,s,v} (type_of% @liftable_corner.{k,s,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@liftable_corner.{k,s,v}, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejectedLaw
  dependence := fun _ => by
    refine ⟨⟨F, Vertex, edges, weights, 2, inferInstance⟩, liftableQuotient (lift swap), 1, ?_⟩
    change rowPerm edges swap ≠ rowPerm edges 1
    have h : rowPerm (V := Vertex) edges 1 = 1 := by
      ext i
      cases i <;> rfl
    rw [h]
    exact swap_row_ne_one

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@liftable_corner.{k,s,v}) (Realization signature.{k,v}) Type Unit where
  unitName := Lean.Name.str
    (.str `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
      "liftable_corner") "__information_unit"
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
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
    definition := none
    coordinates := #[0, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev quotientSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Inputs.{k,v}
    (fun ⟨_, _, E, w, m, F⟩ =>
      letI := F
      Parameters E w m)
    (fun ⟨_, _, E, w, m, F⟩ =>
      letI := F
      liftable E w m)

def quotientActual : Realization quotientSignature.{k,v} :=
  realize quotientSignature (fun _ ⟨_, _, _, _, _, F⟩ t =>
    letI := F
    liftableQuotient t) (fun e => nomatch e)

def quotientRejected : Realization quotientSignature.{k,v} :=
  realize quotientSignature (fun _ ⟨_, _, _, _, _, F⟩ _ =>
    letI := F
    1) (fun e => nomatch e)

abbrev quotientArena : Arena where
  signature := quotientSignature.{k,v}
  Law A := ∀ {K : Type k} {V : Type v} {E : V → V → Prop} {w : V → V → K} {m : ℕ}
    [Field K] (v₀ : V) (hc : ∀ v, Relation.EqvGen E v₀ v)
    (hw : ∀ v u, E v u → w v u ≠ 0),
    Function.Injective (scalar (E := E) (w := w) (m := m)) ∧
    (liftableQuotient (E := E) (w := w) (m := m)).ker = scalar.range ∧
    (∀ z (a : Parameters E w m), Commute (scalar z) a) ∧
    (∀ q : liftable E w m,
      A.readout () ⟨K, V, E, w, m, inferInstance⟩ (normalizedSection v₀ hc hw q) = q ∧
        (normalizedSection v₀ hc hw q).phase v₀ = 1) ∧
    (∀ a : Parameters E w m,
      a = scalar (a.phase v₀) * normalizedSection v₀ hc hw (liftableQuotient a)) ∧
    ∀ (q r : liftable E w m) (z y : rootsOfUnity (m - 1) K),
      (scalar z * normalizedSection v₀ hc hw q) *
          (scalar y * normalizedSection v₀ hc hw r) =
        scalar (z * y * multiplier v₀ hc hw q r) * normalizedSection v₀ hc hw (q * r)

private theorem label_ne_one :
    liftableQuotient (lift swap) ≠ (1 : liftable edges weights.{k,v} 2) := by
  intro h
  apply swap_row_ne_one
  have he := congrArg (fun q : liftable edges weights.{k,v} 2 => rowPerm edges q.val) h
  change rowPerm edges swap = rowPerm edges 1 at he
  rw [he]
  ext i
  cases i <;> rfl

private theorem quotientRejectedLaw : ¬ quotientArena.{k,v}.Law quotientRejected := by
  intro h
  have reach (i : Vertex.{v}) : Relation.EqvGen edges ⟨false⟩ i := by
    by_cases hi : (⟨false⟩ : Vertex.{v}) = i
    · subst i
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hi
  have support (i j : Vertex.{v}) (hij : edges i j) : weights.{k,v} i j ≠ 0 := by
    simp [weights, show i ≠ j from hij]
  have he := (h ⟨false⟩ reach support).2.2.2.1 (liftableQuotient (lift swap))
  exact label_ne_one he.1.symm

def quotientEvidence : Registration quotientArena.{k,v} (type_of% @central_extension.{k,v}) where
  actual := quotientActual
  bridge := Iff.rfl
  variation := ⟨@central_extension.{k,v}, quotientRejected, quotientRejectedLaw⟩
  sensitivity :=
    Reg.Support.UniverseSingleReadout.sensitivity _ _ _ quotientRejectedLaw
  dependence := fun _ =>
    ⟨⟨F, Vertex, edges, weights, 2, inferInstance⟩, lift swap, lift 1, label_ne_one⟩

def quotientRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@central_extension.{k,v}) (Realization quotientSignature.{k,v}) Type Unit where
  unitName := Lean.Name.str
    (.str `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
      "central_extension") "__information_unit"
  realizationName := ``quotientEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨quotientArena.{k,v}⟩
  objectArena := .source ⟨quotientArena.{k,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quotientArena.{k,v} ⟨quotientEvidence.{k,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize quotientSignature quotientActual.readout quotientActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "arg", "fn", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedNormalizedAutomorphismCocycle
