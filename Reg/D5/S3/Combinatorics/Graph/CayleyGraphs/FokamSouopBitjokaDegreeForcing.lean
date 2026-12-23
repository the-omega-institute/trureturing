import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing

/-! The order and forcing criteria depend on the degree even for an empty pattern graph. -/

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing

open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

private theorem not_unbounded_zero.{u} {V : Type u} [Finite V] (F : SimpleGraph V) :
    ¬ Unbounded F 0 := by
  intro h
  obtain ⟨p, _, hinf⟩ := unbounded_iff_exists_infinite.mp h
  exact not_infinite_iff_finite.mpr inferInstance hinf

private theorem exact_degree_of_card {A : Type*} [AddCommGroup A] [Finite A]
    (S : Finset A) (hzero : 0 ∉ S) (hneg : ∀ z ∈ S, -z ∈ S) {d : ℕ} (hcard : S.card = d) :
    ExactDegree S d := by
  classical
  let : Fintype A := Fintype.ofFinite A
  intro v
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact (CayleyGridDegree.cayley_regular S hzero hneg v).trans hcard

private theorem unbounded_edgeless_three.{u} {V : Type u} [IsEmpty V] :
    Unbounded (⊥ : SimpleGraph V) 3 := by
  classical
  intro N
  let m := N + 3
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let : Fact (2 < m) := ⟨by dsimp [m]; omega⟩
  let A := ZMod m × ZMod 2
  let a : A := (1, 0)
  let b : A := (0, 1)
  let S : Finset A := {a, -a, b}
  have hb : b ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hab : a ≠ b := fun h => zero_ne_one (congrArg Prod.snd h)
  have hnab : -a ≠ b := by
    intro h
    have hz : -(0 : ZMod 2) = 1 := congrArg (fun x : A => x.2) h
    exact zero_ne_one ((neg_zero : -(0 : ZMod 2) = 0).symm.trans hz)
  have hna : a ≠ -a := fun h => ZMod.neg_one_ne_one (congrArg Prod.fst h.symm)
  have ha : a ≠ 0 := fun h => hna (by simp [h])
  have hzero : 0 ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ha.symm, (neg_ne_zero.mpr ha).symm, hb.symm⟩
  have hneg : ∀ z ∈ S, -z ∈ S := by
    intro z hz
    have hnb : -b = b := Prod.ext
      (neg_zero : -(0 : ZMod m) = 0) (ZMod.neg_eq_self_mod_two 1)
    rcases (by simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hz :
      z = a ∨ z = -a ∨ z = b) with rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · rw [neg_neg]
      exact Finset.mem_insert_self _ _
    · rw [hnb]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hcard : S.card = 3 := by
    rw [show S = insert a {-a, b} from rfl, Finset.card_insert_of_notMem (by simp [hna, hab]),
      Finset.card_insert_of_notMem (by simp [hnab]), Finset.card_singleton]
  let G := addCayley (S : Set A)
  have adj (x y : A) : G.Adj x y ↔ y - x ∈ S :=
    CayleySquare.cayley_adj_iff _ hzero hneg x y
  have hstep (k : ℕ) : G.Reachable 0 ((k : ZMod m), 0) := by
    induction k with
    | zero => exact Reachable.refl _
    | succ k ih =>
      apply ih.trans
      apply Adj.reachable
      apply (adj _ _).mpr
      change ((k.succ : ZMod m) - (k : ZMod m), 0 - 0) ∈ S
      simp [S, a, Nat.cast_succ]
  have hG : G.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun ⟨x, y⟩ => ?_⟩
    have hx : G.Reachable 0 (x, 0) := by simpa using hstep x.val
    have hy : y = 0 ∨ y = 1 := by
      have hlt := ZMod.val_lt y
      rcases show y.val = 0 ∨ y.val = 1 by omega with h | h
      · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
      · exact Or.inr (ZMod.val_injective 2 (by rwa [ZMod.val_one'' (by decide : 2 ≠ 1)]))
    rcases hy with rfl | rfl
    · exact hx
    · apply hx.trans
      apply Adj.reachable
      apply (adj _ _).mpr
      change (x - x, (1 : ZMod 2) - 0) ∈ S
      rw [sub_self, sub_zero]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hN : N ≤ Nat.card A := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, A]
    dsimp [m]
    omega
  let e : (⊥ : SimpleGraph V) ↪g G :=
    { toEmbedding := ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩
      map_rel_iff' := fun {v} => isEmptyElim v }
  have hd : ExactDegree S 3 := exact_degree_of_card (A := A) S hzero hneg hcard
  refine ⟨A, inferInstance, G, hG, hN, ⟨e⟩, A, inferInstance, inferInstance,
    S, hzero, hneg, hd, ?_⟩
  exact ⟨SimpleGraph.Embedding.refl (G := G)⟩


namespace UnboundedReadout

abbrev Params.{u} := Σ V : Type u, SimpleGraph V

abbrev signature.{u} : Signature where
  Params := Params.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual.{u} : Realization signature.{u} :=
  realize signature.{u}
    (fun _ p d => @decide (Unbounded p.2 d) (Classical.propDecidable _)) (fun e => nomatch e)

def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => true) (fun e => nomatch e)

abbrev InfiniteQuotient.{u} {V : Type u} (F : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ p : Pattern F d, p.Passes ∧ Infinite p.Quotient

abbrev RankDeficit.{u} {V : Type u} (F : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ p : Pattern F d, p.Passes ∧ Module.finrank ℤ p.relations < d

abbrev arena.{u} (test : Params.{u} → ℕ → Prop) : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {F : SimpleGraph V} {d : ℕ} [Finite V],
    R.readout () ⟨V, F⟩ d = true ↔ test ⟨V, F⟩ d

private theorem rejected_fails.{u} (test : Params.{u} → ℕ → Prop)
    (hne : ¬ test ⟨ULift.{u} Empty, ⊥⟩ 0) : ¬ (arena test).Law rejected := by
  intro h
  exact hne ((h (V := ULift.{u} Empty) (F := ⊥) (d := 0)).mp rfl)

abbrev Source.{u} (test : Params.{u} → ℕ → Prop) : Prop :=
  ∀ {V : Type u} {F : SimpleGraph V} {d : ℕ} [Finite V],
    Unbounded F d ↔ test ⟨V, F⟩ d

private theorem source_bridge.{u} (test : Params.{u} → ℕ → Prop) :
    Source test ↔ (arena test).Law actual := by
  constructor <;> intro h V F d inst <;>
    simpa only [actual, realize, decide_eq_true_eq] using @h V F d inst

private theorem readout_dependence.{u} : ObservationalDependence signature.{u} actual := by
  rintro ⟨⟩
  refine ⟨⟨ULift.{u} Empty, ⊥⟩, 0, 3, ?_⟩
  let F : SimpleGraph (ULift.{u} Empty) := ⊥
  have hn : ¬ Unbounded F 0 := not_unbounded_zero F
  have hy : Unbounded F 3 := unbounded_edgeless_three
  change @decide (Unbounded F 0) (Classical.propDecidable _) ≠
    @decide (Unbounded F 3) (Classical.propDecidable _)
  simp [hn, hy]

private theorem readout_sensitivity.{u} (test : Params.{u} → ℕ → Prop)
    (hbad : ¬ (arena test).Law rejected) : Sensitivity (arena test) actual := by
  constructor
  · intro i
    exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, hbad⟩
  · intro e
    exact nomatch e

abbrev infiniteArena.{u} := arena.{u} (fun p => InfiniteQuotient p.2)

abbrev rankArena.{u} := arena.{u} (fun p => RankDeficit p.2)

private theorem infinite_rejected.{u} : ¬ infiniteArena.{u}.Law rejected :=
  rejected_fails _ (fun ⟨_, _, h⟩ => not_infinite_iff_finite.mpr inferInstance h)

private theorem rank_rejected.{u} : ¬ rankArena.{u}.Law rejected :=
  rejected_fails _ (fun ⟨_, _, h⟩ => Nat.not_lt_zero _ h)

noncomputable def infiniteFamily.{u} :
    Registration infiniteArena.{u} (type_of% (@unbounded_iff_exists_infinite.{u})) where
  actual := actual
  bridge := source_bridge (fun p => InfiniteQuotient p.2)
  variation :=
    ⟨(source_bridge (fun p => InfiniteQuotient p.2)).mp (@unbounded_iff_exists_infinite.{u}),
      rejected, infinite_rejected⟩
  sensitivity := readout_sensitivity _ infinite_rejected
  dependence := readout_dependence

noncomputable def rankFamily.{u} :
    Registration rankArena.{u} (type_of% (@unbounded_iff_exists_rank_lt.{u})) where
  actual := actual
  bridge := source_bridge (fun p => RankDeficit p.2)
  variation :=
    ⟨(source_bridge (fun p => RankDeficit p.2)).mp (@unbounded_iff_exists_rank_lt.{u}),
      rejected, rank_rejected⟩
  sensitivity := readout_sensitivity _ rank_rejected
  dependence := readout_dependence

noncomputable def infiniteRegistration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, 0, 0, 0, 0, 0}
      (@unbounded_iff_exists_infinite.{u}) (Realization signature.{u}) Type Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
    "unbounded_iff_exists_infinite") "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing.UnboundedReadout
    "infiniteFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨infiniteArena⟩
  objectArena := .source ⟨infiniteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source infiniteArena ⟨infiniteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p d => @decide (Unbounded p.2 d) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def rankRegistration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, 0, 0, 0, 0, 0}
      (@unbounded_iff_exists_rank_lt.{u}) (Realization signature.{u}) Type Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
    "unbounded_iff_exists_rank_lt") "__information_unit"
  realizationName := Lean.Name.str
    `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing.UnboundedReadout
    "rankFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨rankArena⟩
  objectArena := .source ⟨rankArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rankArena ⟨rankFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p d => @decide (Unbounded p.2 d) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end UnboundedReadout

namespace ForcingReadout

abbrev Params.{u} :=
  Σ V : Type u, Σ F : SimpleGraph V, Σ _ : Fintype V, DecidableRel F.Adj

abbrev signature.{u} : Signature where
  Params := Params.{u}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ p d =>
    @decide (@Forces p.1 p.2.1 p.2.2.1 p.2.2.2 d) (Classical.propDecidable _))
    (fun e => nomatch e)

def rejected.{u} : Realization signature.{u} :=
  realize signature.{u} (fun _ _ _ => true) (fun e => nomatch e)

abbrev arena.{u} : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} {F : SimpleGraph V} [fV : Fintype V] [aF : DecidableRel F.Adj],
    (∃ d, F.maxDegree + 2 < d ∧ R.readout () ⟨V, F, fV, aF⟩ d = true) ↔
      ∀ p : Pattern F (F.maxDegree + 3), p.Passes →
        Module.finrank ℤ p.relations = F.maxDegree + 3

private theorem rejected_fails.{u} : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let F : SimpleGraph (ULift.{u} Empty) := ⊥
  have hΔ : F.maxDegree = 0 := maxDegree_of_subsingleton F
  have hfull := (h (F := F)).mp ⟨3, by rw [hΔ]; decide, rfl⟩
  obtain ⟨p, hp, hr⟩ :=
    unbounded_iff_exists_rank_lt.mp (unbounded_edgeless_three (V := ULift.{u} Empty))
  rw [hΔ] at hfull
  exact (Nat.ne_of_lt hr) (hfull p hp)

private theorem source_bridge.{u} : (type_of% (@result.{u})) ↔ arena.{u}.Law actual := by
  constructor <;> intro h V F fV aF <;>
    simpa only [actual, realize, decide_eq_true_eq] using @h V F fV aF

noncomputable def family.{u} : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@result.{u}), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_fails⟩
    · intro e
      exact nomatch e
  dependence := by
    classical
    rintro ⟨⟩
    let F : SimpleGraph (ULift.{u} Empty) := ⊥
    refine ⟨⟨_, F, inferInstance, inferInstance⟩, 0, 3, ?_⟩
    change @decide (Forces F 0) (Classical.propDecidable _) ≠
      @decide (Forces F 3) (Classical.propDecidable _)
    have h0 : Forces F 0 :=
      ⟨(maxDegree_of_subsingleton F).le, not_forall.mp (not_unbounded_zero F)⟩
    have h3 : ¬ Forces F 3 := by
      rintro ⟨_, N, hN⟩
      exact hN (unbounded_edgeless_three N)
    simp [h0, h3]

noncomputable def registration.{u} :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, 0, 0, 0, 0, 0}
      (@result.{u}) (Realization signature.{u}) Type Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
    "result") "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing.ForcingReadout.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p d =>
    @decide (@Forces p.1 p.2.1 p.2.2.1 p.2.2.2 d) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end ForcingReadout

end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDegreeForcing
