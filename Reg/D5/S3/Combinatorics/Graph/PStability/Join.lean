import D5.S3.Combinatorics.Graph.PStability.Join
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound observations for the fixed-label perturbation proofs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.PStability.Join

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

open PStableJoin

universe u

abbrev CountParameters := Σ V : Type u, Fintype V

abbrev countSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature CountParameters.{u} (fun p => p.1 → ℕ) (fun _ => ℕ)

def countActual : Realization countSignature.{u} :=
  realize countSignature (fun _ p d => @realizationCount p.1 p.2 d) (fun e => nomatch e)

private def countRejected : Realization countSignature.{u} :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev countArena : Arena where
  signature := countSignature.{u}
  Law R := ∀ {V : Type u} [f : Fintype V] (d : V → ℕ),
    0 < R.readout () ⟨V, f⟩ d ↔ Graphic d

private theorem graphicZero : Graphic (fun _ : ULift.{u} Unit => 0) :=
  ⟨⟨⊥, fun v => by simp [vertexDegree]⟩⟩

private theorem countRejectedFails : ¬ countArena.{u}.Law countRejected.{u} :=
  fun h => (Nat.lt_irrefl 0) ((h (fun _ : ULift.{u} Unit => 0)).mpr graphicZero)

def countFamily : Registration countArena.{u} (type_of% @realizationCount_pos_iff.{u}) where
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨@realizationCount_pos_iff.{u}, countRejected, countRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    countArena.Law countActual countRejected countRejectedFails
  dependence := by
    intro role
    let V := ULift.{u} Unit
    refine ⟨⟨V, inferInstance⟩, fun _ => 0, fun _ => Fintype.card V, ?_⟩
    change realizationCount (fun _ : V => 0) ≠ realizationCount (fun _ : V => Fintype.card V)
    have hpositive := (realizationCount_pos_iff _).2 graphicZero
    have hzero : realizationCount (fun _ : V => Fintype.card V) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨G⟩ := (realizationCount_pos_iff _).1 h
      have hlt := vertexDegree_lt_card G.val (ULift.up ())
      rw [G.property] at hlt
      exact (Nat.lt_irrefl _) hlt
    rw [hzero]
    exact ne_of_gt hpositive
abbrev paddedSignature := countSignature.{u}
abbrev paddedActual := countActual.{u}
abbrev paddedRejected := countRejected.{u}

universe v

abbrev paddedArena : Arena where
  signature := paddedSignature.{u}
  Law R := ∀ {V : Type u} {W : Type v} [f : Fintype V] [Fintype W] (d : V → ℕ),
    realizationCount (paddedDegree (W := W) d) = R.readout () ⟨V, f⟩ d

private theorem paddedRejectedFails : ¬ paddedArena.{u, v}.Law paddedRejected.{u} := by
  intro h
  have bad := h (W := ULift.{v} Unit) (fun _ : ULift.{u} Unit => 0)
  rw [realizationCount_paddedDegree] at bad
  exact (ne_of_gt ((realizationCount_pos_iff _).2 graphicZero)) bad

def paddedFamily : Registration paddedArena.{u, v}
    (type_of% @realizationCount_paddedDegree.{u, v}) where
  actual := paddedActual
  bridge := Iff.rfl
  variation := ⟨@realizationCount_paddedDegree.{u, v}, paddedRejected, paddedRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    paddedArena.Law paddedActual paddedRejected paddedRejectedFails
  dependence := countFamily.dependence

open scoped BigOperators

private abbrev Two := ULift.{u} (Fin 2)

private theorem two_card : Fintype.card Two.{u} = 2 := by
  simp [Two]

private theorem top_degree (v : Two.{u}) :
    vertexDegree (⊤ : SimpleGraph Two.{u}) v = 1 := by
  classical
  unfold vertexDegree
  have h := (@SimpleGraph.degree_eq_card_sub_one Two.{u} ⊤ _
    (fun a b => Classical.propDecidable ((⊤ : SimpleGraph Two.{u}).Adj a b)) v).mpr
    (fun _ hne => (SimpleGraph.top_adj _ _).2 hne)
  simpa only [two_card] using h

private theorem tooLargeZero {V : Type u} [Fintype V] (d : V → ℕ) (v : V)
    (h : Fintype.card V ≤ d v) : realizationCount d = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  obtain ⟨G⟩ := (realizationCount_pos_iff d).1 hpos
  exact (not_lt_of_ge h) (G.property v ▸ vertexDegree_lt_card G.val v)

private theorem upwardAtZeroPositive : 0 < upwardSum (fun _ : Two.{u} => 0) := by
  let i : Two.{u} := ULift.up 0
  let j : Two.{u} := ULift.up 1
  have hij : i ≠ j := by decide
  have hp : s(i, j) ∈ vertexPairs Two.{u} := by simp [vertexPairs, hij]
  have hg : Graphic (raisePair (fun _ : Two.{u} => 0) s(i, j)) := by
    refine ⟨⟨⊤, fun v => ?_⟩⟩
    rw [top_degree]
    have hv : v = i ∨ v = j := by
      rcases v with ⟨v⟩
      fin_cases v <;> simp [i, j]
    rcases hv with rfl | rfl <;> simp [raisePair, Sym2.mem_iff]
  exact lt_of_lt_of_le ((realizationCount_pos_iff _).2 hg)
    (Finset.single_le_sum (f := fun p => realizationCount (raisePair (fun _ => 0) p))
      (fun _ _ => Nat.zero_le _) hp)

private theorem upwardTooLargeZero :
    upwardSum (fun _ : Two.{u} => Fintype.card Two.{u}) = 0 := by
  unfold upwardSum
  refine Finset.sum_eq_zero fun p _ => ?_
  apply tooLargeZero _ (ULift.up 0)
  simp [raisePair]

private theorem upwardAtZeroRatioPositive : 0 < upwardRatio (fun _ : Two.{u} => 0) := by
  have hg : Graphic (fun _ : Two.{u} => 0) :=
    ⟨⟨⊥, fun v => by simp [vertexDegree]⟩⟩
  unfold upwardRatio
  exact div_pos (by exact_mod_cast upwardAtZeroPositive.{u})
    (by exact_mod_cast (realizationCount_pos_iff _).2 hg)

private theorem upwardTooLargeRatioZero :
    upwardRatio (fun _ : Two.{u} => Fintype.card Two.{u}) = 0 := by
  unfold upwardRatio
  rw [upwardTooLargeZero]
  simp

abbrev VertexParameters := Σ V : Type u, Σ _ : Fintype V, V

abbrev vertexSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature VertexParameters.{u}
    (fun p => SimpleGraph p.1) (fun _ => ℕ)

def vertexActual : Realization vertexSignature.{u} :=
  realize vertexSignature (fun _ p G => @vertexDegree p.1 p.2.1 G p.2.2) (fun e => nomatch e)

private def vertexRejected : Realization vertexSignature.{u} :=
  realize vertexSignature (fun _ p _ => @Fintype.card p.1 p.2.1) (fun e => nomatch e)

abbrev vertexArena : Arena where
  signature := vertexSignature.{u}
  Law R := ∀ {V : Type u} [f : Fintype V] (G : SimpleGraph V) (v : V),
    R.readout () ⟨V, f, v⟩ G < Fintype.card V

private theorem vertexRejectedFails : ¬ vertexArena.{u}.Law vertexRejected.{u} :=
  fun h => (Nat.lt_irrefl _) (h (⊥ : SimpleGraph Two.{u}) (ULift.up 0))

def vertexFamily : Registration vertexArena.{u} (type_of% @vertexDegree_lt_card.{u}) where
  actual := vertexActual
  bridge := Iff.rfl
  variation := ⟨@vertexDegree_lt_card.{u}, vertexRejected, vertexRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    vertexArena.Law vertexActual vertexRejected vertexRejectedFails
  dependence := by
    intro role
    let v : Two.{u} := ULift.up 0
    refine ⟨⟨Two.{u}, inferInstance, v⟩, ⊤, ⊥, ?_⟩
    change vertexDegree (⊤ : SimpleGraph Two.{u}) v ≠ vertexDegree ⊥ v
    rw [top_degree]
    simp [vertexDegree]

abbrev UpwardParameters := Σ V : Type u, Σ _ : Fintype V, DecidableEq V

abbrev sumSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature UpwardParameters.{u}
    (fun p => p.1 → ℕ) (fun _ => ℕ)

def sumActual : Realization sumSignature.{u} :=
  realize sumSignature (fun _ p d => @upwardSum p.1 p.2.1 p.2.2 d) (fun e => nomatch e)

private def sumRejected : Realization sumSignature.{u} :=
  realize sumSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev sumArena : Arena where
  signature := sumSignature.{u}
  Law R := ∀ {V : Type u} {W : Type v} [f : Fintype V] [e : DecidableEq V]
    [Fintype W] [DecidableEq W] (d : V → ℕ),
    upwardSum (paddedDegree (W := W) d) = R.readout () ⟨V, f, e⟩ d

private theorem sumRejectedFails : ¬ sumArena.{u, v}.Law sumRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℕ := fun _ => 0
  have bad := h (W := ULift.{v} Unit) d
  rw [upwardSum_paddedDegree] at bad
  have hzero : upwardSum d = 0 := by simp [upwardSum, vertexPairs, d]
  rw [hzero] at bad
  exact zero_ne_one bad

def sumFamily : Registration sumArena.{u, v} (type_of% @upwardSum_paddedDegree.{u, v}) where
  actual := sumActual
  bridge := Iff.rfl
  variation := ⟨@upwardSum_paddedDegree.{u, v}, sumRejected, sumRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    sumArena.Law sumActual sumRejected sumRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance, inferInstance⟩, fun _ => 0,
      fun _ => Fintype.card Two.{u}, ?_⟩
    change upwardSum (fun _ : Two.{u} => 0) ≠
      upwardSum (fun _ : Two.{u} => Fintype.card Two.{u})
    rw [upwardTooLargeZero]
    exact ne_of_gt upwardAtZeroPositive

abbrev ratioSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature UpwardParameters.{u}
    (fun p => p.1 → ℕ) (fun _ => ℚ)

def ratioActual : Realization ratioSignature.{u} :=
  realize ratioSignature (fun _ p d => @upwardRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e)

private def ratioRejected : Realization ratioSignature.{u} :=
  realize ratioSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev ratioArena : Arena where
  signature := ratioSignature.{u}
  Law R := ∀ {V : Type u} {W : Type v} [f : Fintype V] [e : DecidableEq V]
    [Fintype W] [DecidableEq W] (d : V → ℕ) (_ : Graphic d),
    upwardRatio (paddedDegree (W := W) d) = R.readout () ⟨V, f, e⟩ d ∧
      0 < realizationCount (paddedDegree (W := W) d) ∧ 0 < realizationCount d

private theorem ratioRejectedFails : ¬ ratioArena.{u, v}.Law ratioRejected.{u} := by
  intro h
  let d : ULift.{u} (Fin 0) → ℕ := fun _ => 0
  have hgraphic : Graphic d := ⟨⟨⊥, fun v => Fin.elim0 v.down⟩⟩
  have bad := (h (W := ULift.{v} Unit) d hgraphic).1
  rw [(upwardRatio_paddedDegree d hgraphic).1] at bad
  have hzero : upwardRatio d = 0 := by simp [upwardRatio, upwardSum, vertexPairs, d]
  rw [hzero] at bad
  exact zero_ne_one bad

def ratioFamily : Registration ratioArena.{u, v} (type_of% @upwardRatio_paddedDegree.{u, v}) where
  actual := ratioActual
  bridge := Iff.rfl
  variation := ⟨@upwardRatio_paddedDegree.{u, v}, ratioRejected, ratioRejectedFails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    ratioArena.Law ratioActual ratioRejected ratioRejectedFails
  dependence := by
    intro role
    refine ⟨⟨Two.{u}, inferInstance, inferInstance⟩, fun _ => 0,
      fun _ => Fintype.card Two.{u}, ?_⟩
    change upwardRatio (fun _ : Two.{u} => 0) ≠
      upwardRatio (fun _ : Two.{u} => Fintype.card Two.{u})
    rw [upwardTooLargeRatioZero]
    exact ne_of_gt upwardAtZeroRatioPositive

def paddedRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizationCount_paddedDegree.{u, v}) (Realization paddedSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Join "realizationCount_paddedDegree")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Join.paddedFamily
  realizationSource := none
  generated := false
  arena := .source ⟨paddedArena.{u, v}⟩
  objectArena := .source ⟨paddedArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source paddedArena.{u, v} ⟨paddedFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize paddedSignature.{u}
    (fun _ p d => @realizationCount p.1 p.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Join
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@realizationCount_pos_iff.{u}) (Realization countSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Join "realizationCount_pos_iff")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Join.countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena.{u}⟩
  objectArena := .source ⟨countArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena.{u} ⟨countFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize countSignature.{u}
    (fun _ p d => @realizationCount p.1 p.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Join
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def vertexRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@vertexDegree_lt_card.{u}) (Realization vertexSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Join "vertexDegree_lt_card")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Join.vertexFamily
  realizationSource := none
  generated := false
  arena := .source ⟨vertexArena.{u}⟩
  objectArena := .source ⟨vertexArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source vertexArena.{u} ⟨vertexFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize vertexSignature.{u}
    (fun _ p G => @vertexDegree p.1 p.2.1 G p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Join
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@upwardSum_paddedDegree.{u, v}) (Realization sumSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Join "upwardSum_paddedDegree")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Join.sumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sumArena.{u, v}⟩
  objectArena := .source ⟨sumArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sumArena.{u, v} ⟨sumFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sumSignature.{u}
    (fun _ p d => @upwardSum p.1 p.2.1 p.2.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Join
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def ratioRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@upwardRatio_paddedDegree.{u, v}) (Realization ratioSignature.{u}) Unit Unit where
  unitName := .str
    (.str `D5.S3.Combinatorics.Graph.PStability.Join "upwardRatio_paddedDegree")
    "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.PStability.Join.ratioFamily
  realizationSource := none
  generated := false
  arena := .source ⟨ratioArena.{u, v}⟩
  objectArena := .source ⟨ratioArena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ratioArena.{u, v} ⟨ratioFamily.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize ratioSignature.{u}
    (fun _ p d => @upwardRatio p.1 p.2.1 p.2.2 d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.PStability.Join
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.PStability.Join
