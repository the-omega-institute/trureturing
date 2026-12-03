import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
import Reg.Support.DependentFamily

/-! Source-bound observations for exact pullbacks of point-determining graphs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup

open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private theorem top_neighborSet_injective.{u} (A : Type u) :
    Function.Injective (⊤ : SimpleGraph A).neighborSet := by
  intro x y h
  by_contra hne
  have hy : x ∈ (⊤ : SimpleGraph A).neighborSet y := fun hy => hne hy.symm
  rw [← h] at hy
  exact (⊤ : SimpleGraph A).irrefl hy

namespace Collision

abbrev signature.{u,w} : Signature :=
  { Params := Σ X : Type u, Σ W : Type w, X → W
    State := fun p => p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => p.2.1
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u,w} : Realization signature.{u,w} :=
  realize signature.{u,w} (fun _ p x => p.2.2 x) (fun e => nomatch e)

private def rejected.{u,w} : Realization signature.{u,w} :=
  realize signature.{u,w} (fun _ p x => p.2.2 (Classical.choice (show Nonempty p.1 from ⟨x⟩)))
    (fun e => nomatch e)

abbrev arena.{u,v,w} : Arena where
  signature := signature.{u,w}
  Law R := ∀ {X : Type u} {I : Type v} {W : Type w}
    {G : SimpleGraph I} {H : SimpleGraph W} {p : X → I},
    Function.Surjective p → Function.Injective G.neighborSet →
    ∀ {f : X → W}, H.comap f = G.comap p →
    ∀ {x y : X}, R.readout () ⟨X, W, f⟩ x = f y → p x = p y

private theorem rejected_law.{u,v,w} : ¬ arena.{u,v,w}.Law rejected.{u,w} := by
  intro h
  let p : ULift.{u} Bool → ULift.{v} Bool := fun x => ⟨x.down⟩
  let f : ULift.{u} Bool → ULift.{w} Bool := fun x => ⟨x.down⟩
  have hp : Function.Surjective p := fun x => ⟨⟨x.down⟩, by cases x; rfl⟩
  have hfull : (⊤ : SimpleGraph (ULift.{w} Bool)).comap f =
      (⊤ : SimpleGraph (ULift.{v} Bool)).comap p := by
    ext x y
    change ULift.up.{w} x.down ≠ ULift.up.{w} y.down ↔
      ULift.up.{v} x.down ≠ ULift.up.{v} y.down
    simp
  let x₀ : ULift.{u} Bool := ⟨false⟩
  let x₁ : ULift.{u} Bool := ⟨true⟩
  let chosen : ULift.{u} Bool := Classical.choice ⟨x₀⟩
  have hdistinct : p x₀ ≠ p x₁ := fun he => Bool.false_ne_true (congrArg ULift.down he)
  cases hc : chosen.down with
  | false =>
    have he : rejected.readout () ⟨ULift.{u} Bool, ULift.{w} Bool, f⟩ x₁ = f x₀ :=
      congrArg (fun b : Bool => ULift.up.{w} b) hc
    exact hdistinct (h (p := p) hp (top_neighborSet_injective _) hfull he).symm
  | true =>
    have he : rejected.readout () ⟨ULift.{u} Bool, ULift.{w} Bool, f⟩ x₀ = f x₁ :=
      congrArg (fun b : Bool => ULift.up.{w} b) hc
    exact hdistinct (h (p := p) hp (top_neighborSet_injective _) hfull he)

def source_registration.{u,v,w} :
    Registration arena.{u,v,w} (type_of% (@eq_block_of_image_eq.{u,v,w})) where
  actual := actual.{u,w}
  bridge := Iff.rfl
  variation := ⟨@eq_block_of_image_eq.{u,v,w}, rejected.{u,w}, rejected_law.{u,v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let f : ULift.{u} Bool → ULift.{w} Bool := fun x => ⟨x.down⟩
    refine ⟨⟨ULift.{u} Bool, ULift.{w} Bool, f⟩, ⟨false⟩, ⟨true⟩, ?_⟩
    intro h
    exact Bool.false_ne_true (congrArg ULift.down h)

def registration.{u,v,w} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@eq_block_of_image_eq.{u,v,w}) (Realization signature.{u,w}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup.Collision
    "eq_block_of_image_eq_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup.Collision
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source_registration.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u,w} (fun _ p x => p.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
    definition := none
    coordinates := #[0, 2, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Collision

namespace UsedVertices

-- Keep the two source universes rigid even though these fields use their maximum.
set_option linter.checkUnivs false in
abbrev signature.{v,w} : Signature :=
  { Params := Σ I : Type v, Σ _ : Type w, I → ℕ
    State := fun p => (Σ i, Fin (p.2.2 i)) → p.2.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ _ => ℕ
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{v,w} : Realization signature.{v,w} :=
  realize signature.{v,w} (fun _ _ f => Nat.card (Set.range f)) (fun e => nomatch e)

private def rejected.{v,w} : Realization signature.{v,w} :=
  realize signature.{v,w} (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
abbrev arena.{v,w} : Arena where
  signature := signature.{v,w}
  Law R := ∀ {I : Type v} {W : Type w} {G : SimpleGraph I} {H : SimpleGraph W}
    [Finite I] {m : I → ℕ},
    (∀ i, 0 < m i) → Function.Injective G.neighborSet →
    ∀ {f : (Σ i, Fin (m i)) → W}, H.comap f = blowup G m →
    Nat.card I ≤ R.readout () ⟨I, W, m⟩ f ∧
      (Nat.card (Set.range f) = Nat.card I →
        fiberSizes f = (letI := Fintype.ofFinite I; Finset.univ.val.map m))

private theorem rejected_law.{v,w} : ¬ arena.{v,w}.Law rejected.{v,w} := by
  intro h
  let f : (Σ _ : ULift.{v} Unit, Fin 1) → ULift.{w} Unit := fun _ => ⟨()⟩
  have hfull : (⊥ : SimpleGraph (ULift.{w} Unit)).comap f =
      blowup (⊥ : SimpleGraph (ULift.{v} Unit)) (fun _ => 1) := rfl
  have hb := (h (m := fun _ => 1) (fun _ => Nat.zero_lt_succ 0)
    (fun {_ _} _ => Subsingleton.elim _ _) hfull).1
  have hp : 0 < Nat.card (ULift.{v} Unit) := Nat.card_pos
  exact hp.not_ge hb

def source_registration.{v,w} : Registration arena.{v,w} (type_of% (@blowup_fiberSizes.{v,w})) where
  actual := actual.{v,w}
  bridge := Iff.rfl
  variation := ⟨@blowup_fiberSizes.{v,w}, rejected.{v,w}, rejected_law.{v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let p : signature.Params := ⟨ULift.{v} Unit, ULift.{w} Bool, fun _ => 2⟩
    let f : signature.State p := fun _ => ⟨false⟩
    let g : signature.State p := fun x => ⟨decide (x.2 = 1)⟩
    refine ⟨p, f, g, ?_⟩
    change Nat.card (Set.range f) ≠ Nat.card (Set.range g)
    have hf : Nat.card (Set.range f) = 1 := by
      rw [show Set.range f = {ULift.up false} from Set.range_const]
      simp
    have hg : Function.Surjective g := by
      rintro ⟨x⟩
      cases x
      · exact ⟨⟨⟨()⟩, 0⟩, by decide⟩
      · exact ⟨⟨⟨()⟩, 1⟩, by decide⟩
    let e : Set.range g ≃ ULift.{w} Bool := Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun y => ⟨⟨y, hg y⟩, rfl⟩⟩
    rw [hf, Nat.card_congr e, Nat.card_ulift, Nat.card_eq_fintype_card]
    decide

def registration.{v,w} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@blowup_fiberSizes.{v,w}) (Realization signature.{v,w}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup.UsedVertices
    "blowup_fiberSizes_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup.UsedVertices
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v,w}⟩
  objectArena := .source ⟨arena.{v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v,w} ⟨source_registration.{v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{v,w}
    (fun _ _ f => Nat.card (Set.range f)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UsedVertices

namespace PrescribedFiberCount

abbrev signature.{v} : Signature :=
  { Params := Σ I : Type v, I → ℕ
    State := fun p => SimpleGraph p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => SimpleGraph (Σ i, Fin (p.2 i))
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{v} : Realization signature.{v} :=
  realize signature.{v} (fun _ p G => blowup G p.2) (fun e => nomatch e)

private def rejected.{v} : Realization signature.{v} :=
  realize signature.{v} (fun _ _ _ => ⊤) (fun e => nomatch e)

abbrev arena.{v,w} : Arena where
  signature := signature.{v}
  Law R := ∀ {I : Type v} {W : Type w} {G : SimpleGraph I} {H : SimpleGraph W}
    [Finite I] [Finite W] {m : I → ℕ},
    (∀ i, 0 < m i) → (G ↪g H) →
    0 < Nat.card {f : (Σ i, Fin (m i)) → W //
      H.comap f = R.readout () ⟨I, m⟩ G ∧
        fiberSizes f = (letI := Fintype.ofFinite I; Finset.univ.val.map m)}

private theorem rejected_law.{v,w} : ¬ arena.{v,w}.Law rejected.{v} := by
  intro h
  let e : (⊥ : SimpleGraph (ULift.{v} Unit)) ↪g (⊥ : SimpleGraph (ULift.{w} Unit)) :=
    { toEmbedding :=
        { toFun := fun _ => ⟨()⟩
          inj' := fun {_ _} _ => Subsingleton.elim _ _ }
      map_rel_iff' := Iff.rfl }
  have hb := h (m := fun _ => 2) (fun _ => by decide) e
  let z₀ : (Σ _ : ULift.{v} Unit, Fin 2) := ⟨⟨()⟩, 0⟩
  let z₁ : (Σ _ : ULift.{v} Unit, Fin 2) := ⟨⟨()⟩, 1⟩
  obtain ⟨⟨⟨f, hf, _⟩⟩, _⟩ := Nat.card_pos_iff.mp hb
  have hadj : (⊤ : SimpleGraph (Σ _ : ULift.{v} Unit, Fin 2)).Adj z₀ z₁ := by
    change z₀ ≠ z₁
    intro he
    exact (by decide : (0 : Fin 2) ≠ 1)
      (congrArg (fun z : (Σ _ : ULift.{v} Unit, Fin 2) => z.2) he)
  rw [← show (⊥ : SimpleGraph (ULift.{w} Unit)).comap f = ⊤ from hf] at hadj
  exact hadj

def source_registration.{v,w} :
    Registration arena.{v,w} (type_of% (@blowup_fiberSizes_pos.{v,w})) where
  actual := actual.{v}
  bridge := Iff.rfl
  variation := ⟨@blowup_fiberSizes_pos.{v,w}, rejected.{v}, rejected_law.{v,w}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let p : signature.Params := ⟨ULift.{v} Bool, fun _ => 1⟩
    refine ⟨p, ⊥, ⊤, ?_⟩
    intro he
    have hd : (blowup (⊤ : SimpleGraph (ULift.{v} Bool)) (fun _ => 1)).Adj
        ⟨⟨false⟩, 0⟩ ⟨⟨true⟩, 0⟩ :=
      fun he => Bool.false_ne_true (congrArg ULift.down he)
    change blowup (⊥ : SimpleGraph (ULift.{v} Bool)) (fun _ => 1) =
      blowup (⊤ : SimpleGraph (ULift.{v} Bool)) (fun _ => 1) at he
    rw [← he] at hd
    exact hd

def registration.{v,w} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@blowup_fiberSizes_pos.{v,w}) (Realization signature.{v}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup.PrescribedFiberCount
    "blowup_fiberSizes_pos_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup.PrescribedFiberCount
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{v,w}⟩
  objectArena := .source ⟨arena.{v,w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{v,w} ⟨source_registration.{v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{v} (fun _ p G => blowup G p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg",
        "arg", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrescribedFiberCount

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
