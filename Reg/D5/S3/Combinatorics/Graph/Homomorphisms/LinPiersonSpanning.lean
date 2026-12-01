import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.LinPiersonSpanning.Witnesses
import Reg.Support.SingleDependentReadout

/-! Source-bound observations for Lin–Pierson's graph counts and spanning bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning

open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup (fiberSizes)
open LinPiersonClone
open Filter Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open _root_.Reg.Support.LinPiersonSpanning.Witnesses

private abbrev singleSignature := _root_.Reg.Support.SingleDependentReadout.signature

namespace FailureBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n =>
    min 1 (((n - 1 : ℕ) * graphCount (n - 1) : ℕ) / (graphCount n : ℝ))) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 0 ≤ 1 - classProportion (ClassSpans n) ∧
    1 - classProportion (ClassSpans n) ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := (h 0).2
  change 1 - classProportion (ClassSpans 0) ≤ (-1 : ℝ) at hb
  linarith [(one_sub_spanningProportion_bounds 0).1]

def source_registration : Registration arena (type_of% (@one_sub_spanningProportion_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_sub_spanningProportion_bounds, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change min (1 : ℝ) (((0 - 1 : ℕ) * graphCount (0 - 1) : ℕ) / (graphCount 0 : ℝ)) ≠
      min 1 (((2 - 1 : ℕ) * graphCount (2 - 1) : ℕ) / (graphCount 2 : ℝ))
    have h1 : (0 : ℝ) < graphCount 1 := by exact_mod_cast graph_count_positive 1
    have h2 : (0 : ℝ) < graphCount 2 := by exact_mod_cast graph_count_positive 2
    norm_num
    exact (lt_min zero_lt_one (div_pos h1 h2)).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_sub_spanningProportion_bounds) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.FailureBound
    "one_sub_spanningProportion_bounds_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.FailureBound.source_registration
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
    min 1 (((n - 1 : ℕ) * graphCount (n - 1) : ℕ) / (graphCount n : ℝ))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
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

end FailureBound

namespace InducedOrder

abbrev signature.{u} : Signature :=
  { Params := Unit
    State := fun _ => Type u
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ _ => ℕ
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ A => Nat.card A) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Finite V],
    Function.Injective G.neighborSet → ∀ {k : ℕ}, 0 < k → k ≤ R.readout () () V →
    ∃ s : Finset V, s.card = k ∧ Function.Injective (G.induce (s : Set V)).neighborSet

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨s, hs, _⟩ := h (G := (⊥ : SimpleGraph (ULift.{u} Unit)))
    (fun {_ _} _ => Subsingleton.elim _ _) (k := 2) (by decide) (by decide)
  let := Fintype.ofFinite (ULift.{u} Unit)
  have hc := s.card_le_univ
  rw [hs, ← Nat.card_eq_fintype_card, Nat.card_ulift,
    Nat.card_eq_fintype_card, Fintype.card_unit] at hc
  omega

def source_registration.{u} :
    Registration arena.{u}
      (type_of% (@SimpleGraph.exists_induce_card_neighborSet_injective.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation :=
    ⟨@SimpleGraph.exists_induce_card_neighborSet_injective.{u}, rejected.{u}, rejected_law.{u}⟩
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
    refine ⟨(), ULift.{u} (Fin 0), ULift.{u} Unit, ?_⟩
    change Nat.card (ULift.{u} (Fin 0)) ≠ Nat.card (ULift.{u} Unit)
    rw [Nat.card_ulift, Nat.card_ulift, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_unit]
    decide

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@SimpleGraph.exists_induce_card_neighborSet_injective.{u})
      (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.InducedOrder
    "exists_induce_card_neighborSet_injective_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.InducedOrder.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ A => Nat.card A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InducedOrder

namespace RowSpan

abbrev signature : Signature :=
  singleSignature ℕ (fun n => Set (n.Partition → ℚ))
    (fun n => Submodule ℚ (n.Partition → ℚ))

def actual : Realization signature :=
  realize signature (fun _ _ rows => Submodule.span ℚ rows) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ⊥) (fun e => nomatch e)

abbrev arena.{u,v} : Arena where
  signature := signature
  Law R := ∀ {V : Type u} {W : Type v} [Finite V] [Finite W] (H : SimpleGraph W) (n : ℕ),
    R.readout () n (Set.range (fun G : SimpleGraph V => homRow H G n)) =
      Submodule.span ℚ (Set.range (fun G : SimpleGraph V => fullRow H G n))

private theorem rejected_law.{u,v} : ¬ arena.{u,v}.Law rejected := by
  intro h
  let H : SimpleGraph (ULift.{v} (Fin 0)) := ⊥
  have hb := h (V := ULift.{u} (Fin 0)) H 0
  change ⊥ = Submodule.span ℚ
    (Set.range (fun G : SimpleGraph (ULift.{u} (Fin 0)) => fullRow H G 0)) at hb
  let f := fullRow H (⊥ : SimpleGraph (ULift.{u} (Fin 0))) 0
  have hmem : f ∈ Submodule.span ℚ
      (Set.range (fun G : SimpleGraph (ULift.{u} (Fin 0)) => fullRow H G 0)) :=
    Submodule.subset_span (Set.mem_range_self (⊥ : SimpleGraph (ULift.{u} (Fin 0))))
  rw [← hb, Submodule.mem_bot] at hmem
  let p : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have hpos : 0 < f p := by
    apply Nat.cast_pos.mpr
    apply Nat.card_pos_iff.mpr
    let g : ULift.{u} (Fin 0) → ULift.{v} (Fin 0) := fun x => x.down.elim0
    refine ⟨⟨⟨g, rfl, ?_⟩⟩, inferInstance⟩
    have : IsEmpty (Set.range g) := ⟨fun w => w.val.down.elim0⟩
    simp [fiberSizes, p]
  exact hpos.ne' (congrFun hmem p)

def source_registration.{u,v} :
    Registration arena.{u,v} (type_of% (@span_homRow_eq_span_fullRow.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@span_homRow_eq_span_fullRow.{u,v}, rejected, rejected_law.{u,v}⟩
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
    let p : Nat.Partition 0 := ⟨0, by simp, by simp⟩
    let f : Nat.Partition 0 → ℚ := fun _ => 1
    refine ⟨0, ∅, {f}, ?_⟩
    change Submodule.span ℚ ∅ ≠ Submodule.span ℚ {f}
    rw [Submodule.span_empty]
    intro he
    have hf : f ∈ Submodule.span ℚ {f} := Submodule.subset_span (Set.mem_singleton f)
    rw [← he, Submodule.mem_bot] at hf
    exact (by decide : (1 : ℚ) ≠ 0) (congrFun hf p)

def registration.{u,v} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@span_homRow_eq_span_fullRow.{u,v}) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.RowSpan
    "span_homRow_eq_span_fullRow_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.RowSpan.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ rows => Submodule.span ℚ rows) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowSpan

namespace VertexDeletion

abbrev signature.{u} : Signature :=
  { Params := Σ V : Type u, SimpleGraph V
    State := fun p => p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => Set p.1
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => p.2.neighborSet x) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => (⊤ : SimpleGraph p.1).neighborSet x) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} [Finite V] [Nonempty V],
    Function.Injective (R.readout () ⟨V, G⟩) →
    ∃ v : V, Function.Injective (G.induce {w : V | w ≠ v}).neighborSet

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  classical
  intro h
  let V := ULift.{u} (Fin 3)
  have hinj : Function.Injective (rejected.readout () ⟨V, (⊥ : SimpleGraph V)⟩) := by
    intro x y he
    by_contra hne
    have hy : x ∈ (⊤ : SimpleGraph V).neighborSet y := fun hy => hne hy.symm
    change (⊤ : SimpleGraph V).neighborSet x = (⊤ : SimpleGraph V).neighborSet y at he
    rw [← he] at hy
    exact (⊤ : SimpleGraph V).irrefl hy
  obtain ⟨v, hv⟩ := h hinj
  have hc : Fintype.card {w : V // w ≠ v} = 2 := by
    change Fintype.card {w : V // ¬ (fun w : V => w = v) w} = 2
    rw [Fintype.card_subtype_compl (fun w : V => w = v), Fintype.card_subtype_eq]
    simp [V]
  have : Nontrivial {w : V // w ≠ v} :=
    Fintype.one_lt_card_iff_nontrivial.mp (hc ▸ (by decide : 1 < 2))
  obtain ⟨x, y, hne⟩ := exists_pair_ne {w : V // w ≠ v}
  exact hne (hv (Set.ext fun _ => Iff.rfl))

def source_registration.{u} :
    Registration arena.{u}
      (type_of% (@SimpleGraph.exists_delete_vertex_neighborSet_injective.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation :=
    ⟨@SimpleGraph.exists_delete_vertex_neighborSet_injective.{u}, rejected.{u}, rejected_law.{u}⟩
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
    let V := ULift.{u} Bool
    let a : V := ⟨false⟩
    let b : V := ⟨true⟩
    refine ⟨⟨V, ⊤⟩, a, b, ?_⟩
    intro h
    change (⊤ : SimpleGraph V).neighborSet a = (⊤ : SimpleGraph V).neighborSet b at h
    have hb : a ∈ (⊤ : SimpleGraph V).neighborSet b :=
      fun he => (by decide : true ≠ false) (congrArg ULift.down he)
    rw [← h] at hb
    exact (⊤ : SimpleGraph V).irrefl hb

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@SimpleGraph.exists_delete_vertex_neighborSet_injective.{u})
      (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.VertexDeletion
    "exists_delete_vertex_neighborSet_injective_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.VertexDeletion
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => p.2.neighborSet x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end VertexDeletion

namespace SpanningNeighborhoods

abbrev signature.{u} : Signature :=
  { Params := Σ W : Type u, SimpleGraph W
    State := fun p => p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => Set p.1
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => p.2.neighborSet x) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => (⊤ : SimpleGraph p.1).neighborSet x) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {W : Type u} {n : ℕ} [Finite W] (H : SimpleGraph W),
    Function.Injective (R.readout () ⟨W, H⟩) → n ≤ Nat.card W → Spans H n

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let W := ULift.{u} (Fin 2)
  have hinj : Function.Injective (rejected.readout () ⟨W, (⊥ : SimpleGraph W)⟩) := by
    intro x y he
    by_contra hne
    have hy : x ∈ (⊤ : SimpleGraph W).neighborSet y := fun hy => hne hy.symm
    change (⊤ : SimpleGraph W).neighborSet x = (⊤ : SimpleGraph W).neighborSet y at he
    rw [← he] at hy
    exact (⊤ : SimpleGraph W).irrefl hy
  have hn : 2 ≤ Nat.card W := by rw [Nat.card_ulift, Nat.card_fin]
  exact empty_target_does_not_span_two (h _ hinj hn)

def source_registration.{u} :
    Registration arena.{u} (type_of% (@spans_of_neighborSet_injective.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@spans_of_neighborSet_injective.{u}, rejected.{u}, rejected_law.{u}⟩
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
    let W := ULift.{u} Bool
    let a : W := ⟨false⟩
    let b : W := ⟨true⟩
    refine ⟨⟨W, ⊤⟩, a, b, ?_⟩
    intro h
    change (⊤ : SimpleGraph W).neighborSet a = (⊤ : SimpleGraph W).neighborSet b at h
    have hb : a ∈ (⊤ : SimpleGraph W).neighborSet b :=
      fun he => (by decide : true ≠ false) (congrArg ULift.down he)
    rw [← h] at hb
    exact (⊤ : SimpleGraph W).irrefl hb

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@spans_of_neighborSet_injective.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.SpanningNeighborhoods
    "spans_of_neighborSet_injective_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.SpanningNeighborhoods
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => p.2.neighborSet x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SpanningNeighborhoods

namespace NonspanningClass

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => (n - 1) * graphCount (n - 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ,
    Nat.card {g : GraphClass n // ¬ ClassSpans n g} ≤ R.readout () () n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let g : GraphClass 2 := Quotient.mk _ (⊥ : SimpleGraph (Fin 2))
  have hnonspanning : ¬ ClassSpans 2 g := by
    intro hg
    apply empty_target_does_not_span_two (W := Fin 2)
    exact (coefficientSpans_iff_spans (⊥ : SimpleGraph (Fin 2)) _).mp hg
  have hp : 0 < Nat.card {g : GraphClass 2 // ¬ ClassSpans 2 g} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨g, hnonspanning⟩⟩, inferInstance⟩
  exact (Nat.not_lt_zero _) (hp.trans_le (h 2))

def source_registration : Registration arena (type_of% (@nonspanningClass_card_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@nonspanningClass_card_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change 0 * graphCount 0 ≠ 1 * graphCount 1
    simpa using (graph_count_positive 1).ne

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@nonspanningClass_card_le) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.NonspanningClass
    "nonspanningClass_card_le_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.NonspanningClass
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
    (fun _ _ n => (n - 1) * graphCount (n - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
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

end NonspanningClass

namespace CoefficientScale

abbrev signature.{u} : Signature where
  Params := Σ W : Type u, Σ n : ℕ, Σ _ : Fintype W, n.Partition
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p m => monomialScale m p.2.2.2) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {W : Type u} {n : ℕ} [fintype : Fintype W] (H : SimpleGraph W)
    (hm : n ≤ Fintype.card W) (G : SimpleGraph (Fin n)) (p : n.Partition),
    (hChromatic H G).coeff (Finsupp.equivFunOnFinite.symm (partitionExponent _ hm p)) =
      R.readout () ⟨W, n, fintype, p⟩ (Fintype.card W) * homRow H G n p

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let H : SimpleGraph (ULift.{u} (Fin 0)) := ⊥
  let G : SimpleGraph (Fin 0) := ⊥
  let p : Nat.Partition 0 := ⟨0, by simp, by simp⟩
  have hn : 0 ≤ Fintype.card (ULift.{u} (Fin 0)) := Nat.zero_le _
  have hz := h H hn G p
  rw [coeff_hChromatic_eq_scale_mul_homRow H hn G p] at hz
  have hpos : 0 < homRow H G 0 p := by
    apply Nat.cast_pos.mpr
    apply Nat.card_pos_iff.mpr
    let f : Fin 0 → ULift.{u} (Fin 0) := Fin.elim0
    refine ⟨⟨⟨f, bot_le, ?_⟩⟩, inferInstance⟩
    have : IsEmpty (Set.range f) := ⟨fun w => w.val.down.elim0⟩
    simp [fiberSizes, p]
  have hs : monomialScale (Fintype.card (ULift.{u} (Fin 0))) p = 1 := by
    simp [monomialScale, p]
  change monomialScale _ p * homRow H G 0 p = 0 * homRow H G 0 p at hz
  rw [hs, one_mul, zero_mul] at hz
  exact hpos.ne' hz

def source_registration.{u} :
    Registration arena.{u} (type_of% (@coeff_hChromatic_eq_scale_mul_homRow.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@coeff_hChromatic_eq_scale_mul_homRow.{u}, rejected.{u}, rejected_law.{u}⟩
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
    let p : Nat.Partition 0 := ⟨0, by simp, by simp⟩
    refine ⟨⟨ULift.{u} (Fin 0), 0, inferInstance, p⟩, 0, 2, ?_⟩
    change monomialScale 0 p ≠ monomialScale 2 p
    norm_num [monomialScale, p, Nat.factorial]

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_hChromatic_eq_scale_mul_homRow.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.CoefficientScale
    "coeff_hChromatic_eq_scale_mul_homRow_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.CoefficientScale
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p m => monomialScale m p.2.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientScale

namespace CoefficientSpanningNeighborhoods

abbrev signature.{u} : Signature :=
  { Params := Σ W : Type u, SimpleGraph W
    State := fun p => p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ p => Set p.1
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => p.2.neighborSet x) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p x => (⊤ : SimpleGraph p.1).neighborSet x) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {W : Type u} {n : ℕ} [Fintype W] (H : SimpleGraph W),
    Function.Injective (R.readout () ⟨W, H⟩) →
    ∀ (hm : n ≤ Fintype.card W), CoefficientSpans H hm

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let W := ULift.{u} (Fin 2)
  have hinj : Function.Injective (rejected.readout () ⟨W, (⊥ : SimpleGraph W)⟩) :=
    complete_neighborSet_injective W
  have hn : 2 ≤ Fintype.card W := by simp [W]
  exact empty_target_does_not_span_two
    ((coefficientSpans_iff_spans (⊥ : SimpleGraph W) hn).mp (h _ hinj hn))

def source_registration.{u} :
    Registration arena.{u} (type_of% (@coeff_hChromatic_span_eq_top.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨@coeff_hChromatic_span_eq_top.{u}, rejected.{u}, rejected_law.{u}⟩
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
    let W := ULift.{u} Bool
    let a : W := ⟨false⟩
    let b : W := ⟨true⟩
    refine ⟨⟨W, ⊤⟩, a, b, ?_⟩
    intro h
    change (⊤ : SimpleGraph W).neighborSet a = (⊤ : SimpleGraph W).neighborSet b at h
    have hb : a ∈ (⊤ : SimpleGraph W).neighborSet b :=
      fun he => (by decide : true ≠ false) (congrArg ULift.down he)
    rw [← h] at hb
    exact (⊤ : SimpleGraph W).irrefl hb

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coeff_hChromatic_span_eq_top.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.CoefficientSpanningNeighborhoods
    "coeff_hChromatic_span_eq_top_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.CoefficientSpanningNeighborhoods
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ p x => p.2.neighborSet x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientSpanningNeighborhoods

namespace ClassCoefficientSpanning

abbrev signature : Signature :=
  singleSignature ℕ (fun n => SimpleGraph (Fin n)) GraphClass

def actual : Realization signature :=
  realize signature (fun _ n H => Quotient.mk (graphIsoSetoid n) H) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ n _ => Quotient.mk (graphIsoSetoid n) ⊥) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (H : SimpleGraph (Fin n)),
    ClassSpans n (R.readout () n H) ↔ CoefficientSpans H (Fintype.card_fin n).ge

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have htop : CoefficientSpans (⊤ : SimpleGraph (Fin 2)) (Fintype.card_fin 2).ge :=
    coeff_hChromatic_span_eq_top _ (complete_neighborSet_injective _) _
  have hb := (h (⊤ : SimpleGraph (Fin 2))).mpr htop
  change ClassSpans 2 (Quotient.mk (graphIsoSetoid 2) ⊥) at hb
  exact empty_target_does_not_span_two
    ((coefficientSpans_iff_spans _ _).mp ((classSpans_mk_iff_coefficientSpans _).mp hb))

def source_registration : Registration arena (type_of% (@classSpans_mk_iff_coefficientSpans)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classSpans_mk_iff_coefficientSpans, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨2, ⊥, ⊤, ?_⟩
    intro he
    change Quotient.mk (graphIsoSetoid 2) ⊥ = Quotient.mk (graphIsoSetoid 2) ⊤ at he
    obtain ⟨e⟩ := Quotient.exact he
    exact (e.symm.map_adj_iff).mpr (show (0 : Fin 2) ≠ 1 by decide)

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classSpans_mk_iff_coefficientSpans) (Realization signature) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.ClassCoefficientSpanning
    "classSpans_mk_iff_coefficientSpans_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.ClassCoefficientSpanning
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
    (fun _ n H => Quotient.mk (graphIsoSetoid n) H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ClassCoefficientSpanning

namespace CoefficientSpanningEquivalence

abbrev signature.{u} : Signature :=
  { Params := Σ _ : Type u, ℕ
    State := fun p => SimpleGraph p.1
    Role := Unit
    finiteRole := inferInstance
    nonemptyRole := inferInstance
    Output := fun _ _ => Bool
    Anchor := Empty
    finiteAnchor := inferInstance }

def actual.{u} : Realization signature.{u} :=
  realize signature.{u}
    (fun _ p H => @decide (Spans H p.2) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => false) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {W : Type u} {n : ℕ} [Fintype W] (H : SimpleGraph W) (hm : n ≤ Fintype.card W),
    CoefficientSpans H hm ↔ R.readout () ⟨W, n⟩ H = true

private theorem rejected_law.{u} : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let W := ULift.{u} (Fin 2)
  have hn : 2 ≤ Fintype.card W := by simp [W]
  have hc := coeff_hChromatic_span_eq_top (⊤ : SimpleGraph W) (complete_neighborSet_injective _) hn
  exact Bool.noConfusion ((h _ hn).mp hc)

def source_registration.{u} :
    Registration arena.{u} (type_of% (@coefficientSpans_iff_spans.{u})) where
  actual := actual.{u}
  bridge := by
    classical
    simp only [actual, realize, decide_eq_true_eq]
  variation := by
    refine ⟨?_, rejected.{u}, rejected_law.{u}⟩
    classical
    intro W n _ H hm
    simpa only [actual, realize, decide_eq_true_eq] using coefficientSpans_iff_spans H hm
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
    classical
    let W := ULift.{u} (Fin 2)
    refine ⟨⟨W, 2⟩, ⊥, ⊤, ?_⟩
    change decide (Spans (⊥ : SimpleGraph W) 2) ≠ decide (Spans (⊤ : SimpleGraph W) 2)
    have hn : 2 ≤ Nat.card W := by rw [Nat.card_ulift, Nat.card_fin]
    have ht := spans_of_neighborSet_injective (⊤ : SimpleGraph W)
      (complete_neighborSet_injective _) hn
    simp [empty_target_does_not_span_two, ht]

def registration.{u} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@coefficientSpans_iff_spans.{u}) (Realization signature.{u}) Unit Unit where
  unitName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.CoefficientSpanningEquivalence
    "coefficientSpans_iff_spans_unit"
  realizationName := .str
    `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.CoefficientSpanningEquivalence
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p H => @decide (Spans H p.2) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CoefficientSpanningEquivalence

private theorem spanning_proportion_diff :
    classProportion (ClassSpans 1) ≠ classProportion (ClassSpans 2) := by
  have h₁ := one_sub_spanningProportion_bounds 1
  have hfirst : classProportion (ClassSpans 1) = 1 := by
    have hupper := h₁.2.trans (min_le_right _ _)
    norm_num at hupper
    linarith [h₁.1]
  let g : GraphClass 2 := Quotient.mk _ (⊥ : SimpleGraph (Fin 2))
  have hbad : ¬ ClassSpans 2 g := by
    intro hg
    apply empty_target_does_not_span_two (W := Fin 2)
    exact (coefficientSpans_iff_spans (⊥ : SimpleGraph (Fin 2)) _).mp hg
  have hc : 0 < Nat.card {g : GraphClass 2 // ¬ ClassSpans 2 g} :=
    Nat.card_pos_iff.mpr ⟨⟨⟨g, hbad⟩⟩, inferInstance⟩
  have hcompl : 0 < classProportion (fun g : GraphClass 2 => ¬ ClassSpans 2 g) :=
    div_pos (by exact_mod_cast hc) (by exact_mod_cast graph_count_positive 2)
  rw [hfirst]
  linarith [classProportion_add_compl (ClassSpans 2)]

namespace SpanningLimit

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => classProportion (ClassSpans n)) (fun e => nomatch e)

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

def source_registration : Registration arena (type_of% (@spanningProportion_tendsto_one)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spanningProportion_tendsto_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    exact ⟨(), 1, 2, spanning_proportion_diff⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@spanningProportion_tendsto_one) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning "SpanningLimit")
    "spanningProportion_tendsto_one_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning "SpanningLimit")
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
    (fun _ _ n => classProportion (ClassSpans n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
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

end SpanningLimit

namespace ExplicitFailureBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => 1 - classProportion (ClassSpans n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3000) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 25 ≤ n → R.readout () () n ≤ 4 * (n : ℝ) * (n - 1 : ℕ) * (1 / 2 : ℝ) ^ n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad := h 25 (by decide)
  change (3000 : ℝ) ≤ 4 * (25 : ℝ) * ((25 - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (25 : ℕ) at bad
  norm_num at bad

def source_registration : Registration arena (type_of% (@one_sub_spanningProportion_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@one_sub_spanningProportion_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    intro he
    apply spanning_proportion_diff
    change 1 - classProportion (ClassSpans 1) = 1 - classProportion (ClassSpans 2) at he
    linarith

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@one_sub_spanningProportion_le) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
      "ExplicitFailureBound")
    "one_sub_spanningProportion_le_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
      "ExplicitFailureBound")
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
    (fun _ _ n => 1 - classProportion (ClassSpans n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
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

end ExplicitFailureBound

namespace AsymptoticFailureBound

abbrev signature : Signature :=
  singleSignature Unit (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ n => 1 - classProportion (ClassSpans n)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧
    ∀ᶠ n in atTop, R.readout () () n ≤
      c n * ((n : ℝ) * (n - 1 : ℕ) * (1 / 2 : ℝ) ^ (n - 1))

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨c, hc, hb⟩
  have hr : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * graphCount (n - 1) / graphCount n)
      atTop (𝓝 0) := by
    refine ((adjacentGraphCount_ratio_tendsto_zero normalizedGraphCount_tendsto_one).comp
      (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  have hlimit := hc.mul (predecessorGraphCount_ratio_isEquivalent.tendsto_nhds hr)
  rw [mul_zero] at hlimit
  have hsmall := (tendsto_order.mp hlimit).2 1 zero_lt_one
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hb, hsmall] with n hle hlt
    exact (not_lt_of_ge hle) hlt
  exact hfalse.exists.choose_spec

def source_registration : Registration arena (type_of% (@spanningFailure_asymptotic_upper)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@spanningFailure_asymptotic_upper, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 1, 2, ?_⟩
    intro he
    apply spanning_proportion_diff
    change 1 - classProportion (ClassSpans 1) = 1 - classProportion (ClassSpans 2) at he
    linarith

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@spanningFailure_asymptotic_upper) (Realization signature) Unit Unit where
  unitName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
      "AsymptoticFailureBound")
    "spanningFailure_asymptotic_upper_unit"
  realizationName := .str
    (.str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
      "AsymptoticFailureBound")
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
    (fun _ _ n => 1 - classProportion (ClassSpans n))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AsymptoticFailureBound

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
