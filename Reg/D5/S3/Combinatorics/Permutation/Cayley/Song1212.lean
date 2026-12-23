import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Permutation.Cayley.Song1212
import Reg.Support.DependentFamily

/-! The minimum-move naturality readout distinguishes the ordered move data. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.Cayley.Song1212
open LeanInformationAudit

namespace Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212

universe u

noncomputable section

private abbrev EliminationFamily :=
  (U : Type u) → [LinearOrder U] → [Fintype U] → (k : ℕ) →
    AugmentedOn U (k+1) ≃ ChainParts (Fintype.card U) k

private abbrev Parameters :=
  Σ _ : EliminationFamily.{u}, Σ U V : Type u,
    Σ orderU : LinearOrder U, Σ orderV : LinearOrder V,
    Σ _ : Fintype U, Σ _ : Fintype V,
      Σ _ : @OrderIso U V orderU.toPartialOrder.toLE orderV.toPartialOrder.toLE, ℕ

private abbrev Parameters.family (p : Parameters.{u}) := p.1
private abbrev Parameters.U (p : Parameters.{u}) := p.2.1
private abbrev Parameters.V (p : Parameters.{u}) := p.2.2.1
private abbrev Parameters.orderU (p : Parameters.{u}) := p.2.2.2.1
private abbrev Parameters.orderV (p : Parameters.{u}) := p.2.2.2.2.1
private abbrev Parameters.finiteU (p : Parameters.{u}) := p.2.2.2.2.2.1
private abbrev Parameters.finiteV (p : Parameters.{u}) := p.2.2.2.2.2.2.1
private abbrev Parameters.iso (p : Parameters.{u}) :
    @OrderIso p.U p.V p.orderU.toPartialOrder.toLE p.orderV.toPartialOrder.toLE :=
  p.2.2.2.2.2.2.2.1
private abbrev Parameters.k (p : Parameters.{u}) := p.2.2.2.2.2.2.2.2

private abbrev signature : Signature where
  Params := Parameters.{u}
  State p := @AugmentedOn p.U p.orderU (p.k+1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := ChainParts (@Fintype.card p.V p.finiteV) p.k
  Anchor := Empty
  finiteAnchor := inferInstance

private def observed (p : Parameters.{u}) (w : signature.State p) :
    signature.Output () p :=
  @transportParts p.U p.V p.orderU p.orderV p.finiteU p.finiteV p.k p.iso
    (@Parameters.family p p.U p.orderU p.finiteU p.k w)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p w => observed p w) (fun e => nomatch e)

private abbrev RunLaw : Prop :=
    (∃ runs : (U : Type u) → [LinearOrder U] → [Fintype U] → (k : ℕ) →
        GeneralOn (WithBot U) k ≃ DerivativeParts U k,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (k : ℕ) (w : GeneralOn (WithBot U) k),
        runs V k (transportGeneral e.withBotCongr w) =
          transportDerivativeParts e (runs U k w)) ∧
      generalCount 0 = 1

def arena : Arena where
  signature := signature.{u}
  Law R :=
    (∃ family : EliminationFamily.{u},
        ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
          (e : U ≃o V) (k : ℕ) (w : AugmentedOn U (k+1)),
          family V k (transportAugmented e w) =
            R.readout () ⟨family, U, V, inferInstance, inferInstance,
              inferInstance, inferInstance, e, k⟩ w) ∧ RunLaw.{u}

private def twoWord (reverse : Bool) : AugmentedOn (Fin 2) 2 := by
  let f : Fin 2 ≃o Fin 2 := OrderIso.refl _
  let g : Fin 2 ≃ Fin 2 := if reverse then Equiv.swap 0 1 else f.toEquiv
  refine ⟨⟨g, g.surjective⟩, ?_, ?_⟩
  · rintro ⟨i, j, r, s, hij, hjr, hrs, _⟩
    have h : s.val < 2 := s.isLt
    change i.val < j.val at hij
    change j.val < r.val at hjr
    change r.val < s.val at hrs
    omega
  · intro i j hij he
    exact hij.lt.ne (g.injective he)

private def part (reverse : Bool) : ChainParts 2 1 :=
  decompose (twoWord reverse)

private theorem part_ne : part false ≠ part true := by
  intro h
  have hw := decompose.injective h
  have h0 := congrArg (fun w : AugmentedOn (Fin 2) 2 => w.val.val 0) hw
  change (0 : Fin 2) = 1 at h0
  exact (by decide : (0 : Fin 2) ≠ 1) h0

private def rejectedAtTwo (x : ChainParts 2 1) : ChainParts 2 1 := by
  classical
  exact if x = part false then part true else part false

private theorem rejectedAtTwo_ne (x : ChainParts 2 1) : x ≠ rejectedAtTwo x := by
  classical
  unfold rejectedAtTwo
  by_cases hx : x = part false
  · simp [hx, part_ne]
  · simp [hx]

private def intervene (n k : ℕ) (x : ChainParts n k) : ChainParts n k :=
  if hn : n = 2 then if hk : k = 1 then by
    subst n
    subst k
    exact rejectedAtTwo x
  else x else x

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p w => intervene (@Fintype.card p.V p.finiteV) p.k (observed p w))
    (fun e => nomatch e)

private theorem transport_refl {U : Type*} [LinearOrder U] {k : ℕ} (w : AugmentedOn U k) :
    transportAugmented (OrderIso.refl U) w = w := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

private theorem intervene_ne (n : ℕ) (h : n = 2) (x : ChainParts n 1) :
    x ≠ intervene n 1 x := by
  subst n
  exact rejectedAtTwo_ne x

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  rintro ⟨⟨family, law⟩, _⟩
  let U := ULift.{u} (Fin 2)
  have hc : Fintype.card U = 2 := by simp [U]
  let z : ChainParts (Fintype.card U) 1 :=
    Equiv.cast (congrArg (fun n => ChainParts n 1) hc.symm) (part false)
  let w := (family U 1).symm z
  have h := law U U (OrderIso.refl U) 1 w
  change family U 1 (transportAugmented (OrderIso.refl U) w) =
    intervene (Fintype.card U) 1 (transportParts (OrderIso.refl U) (family U 1 w)) at h
  rw [transport_refl] at h
  change family U 1 w = intervene (Fintype.card U) 1 (family U 1 w) at h
  exact intervene_ne _ hc _ h

private abbrev Source : Prop :=
  type_of% (_root_.D5.S3.Combinatorics.Permutation.Cayley.Song1212.result.{u})

def registration : Registration arena.{u} Source.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected,
    fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := by
    intro role
    cases role
    let family := Classical.choose (result.{u}.1)
    let U := ULift.{u} (Fin 2)
    have hc : Fintype.card U = 2 := by simp [U]
    let e := Equiv.cast (congrArg (fun n => ChainParts n 1) hc.symm)
    let z₁ := e (part false)
    let z₂ := e (part true)
    refine ⟨⟨family, U, U, inferInstance, inferInstance, inferInstance, inferInstance,
      OrderIso.refl U, 1⟩, (family U 1).symm z₁, (family U 1).symm z₂, ?_⟩
    change family U 1 ((family U 1).symm z₁) ≠ family U 1 ((family U 1).symm z₂)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact fun h => part_ne (e.injective h)

set_option linter.style.longLine false in
def registration_1 :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S3.Combinatorics.Permutation.Cayley.Song1212.result.{u})
      (type_of% (realize signature.{u} (fun _ p w => observed p w) (fun e => nomatch e)))
      Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Permutation.Cayley.Song1212.result
    "Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212/Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212.arena/[anonymous]")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨registration.{u}⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p w => observed p w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.Cayley.Song1212
    definition := none
    coordinates := #[0, 1, 2, 7, 8]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `Elab.async, value := .bool true },
    { name := `internal.cmdlineSnapshots, value := .bool true },
    { name := `linter.mathlibStandardSet, value := .bool true },
    { name := `maxSynthPendingDepth, value := .nat 3 },
    { name := `pp.unicode.fun, value := .bool true },
    { name := `relaxedAutoImplicit, value := .bool false }]

end

end Reg.D5.S3.Combinatorics.Permutation.Cayley.Song1212
