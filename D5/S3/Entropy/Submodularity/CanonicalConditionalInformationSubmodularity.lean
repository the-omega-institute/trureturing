/- GID: D5/S3/Entropy/Submodularity/CanonicalConditionalInformationSubmodularity
   generality: G
   mirror-B: D5/B/S3/Entropy/Submodularity/CanonicalConditionalInformationSubmodularity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Conditional product laws make canonical selected-output information submodular. -/

import D5.S3.Entropy.Submodularity.ConditionalIndependentInformationSubmodularity
import D5.S3.Entropy.Submodularity.MutualInformationChainRule
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Pi

/- Library-search audit trail (2026-08-26):
   * Exact family hits `mutualInformation`, `conditionalMutualInformation`,
     `mutual_information_chain_rule`, and the conditional-product zero
     criterion supply the finite information primitives and are reused below.
   * Body-shape searches for selected dependent tuples hit the canonical
     `jointReadout` family and the adjacent selected-information modules, but
     no current theorem states this submodularity inequality on the exact
     `forall i : selected, Output i.1` carriers.
   * Mathlib's `Equiv.piFinsetUnion`, `Finset.subtypeInsertEquivOption`, and
     `Equiv.piOptionEquivProd` give the proved dependent-product transports.
   * Pinned Mathlib has measure-theoretic conditional-independence APIs but no
     exact theorem for this finite real-valued mutual-information carrier. -/

noncomputable section

namespace D5.S3.Entropy.Submodularity.CanonicalConditionalInformationSubmodularity

open D5.S3.Divergence.ChainRule
open D5.S3.Entropy.MaxEntropy
open D5.S3.Entropy.MutualInformation
open D5.S3.Entropy.MutualInformationEntropy
open D5.S3.Entropy.Submodularity.ConditionalIndependentInformationSubmodularity
  (entropy_reindex conditional_information_diminishes_of_product_slices)
open D5.S3.Entropy.Submodularity.ConditionalMutualInformation
open D5.S3.Entropy.Submodularity.MarkovDataProcessing
open D5.S3.Entropy.Submodularity.MutualInformationChainRule
open D5.S3.Entropy.Submodularity.StrongSubadditivity

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

local instance {alpha : Type*} : DecidableEq alpha := Classical.decEq alpha

private theorem mutual_information_reindex_right
    {Hidden Left Right : Type*}
    [Fintype Hidden] [Fintype Left] [Fintype Right]
    (reindex : Left ≃ Right) (mass : Hidden × Right -> Real)
    (nonnegative : forall value, 0 <= mass value) :
    mutualInformation (fun value : Hidden × Left =>
      mass (value.1, reindex value.2)) = mutualInformation mass := by
  classical
  let reindexJoint : Hidden × Left ≃ Hidden × Right :=
    (Equiv.refl Hidden).prodCongr reindex
  have firstMarginal :
      marginal (fun value : Hidden × Left => mass (value.1, reindex value.2)) =
        marginal mass := by
    funext hidden
    exact Fintype.sum_equiv reindex _ _ (fun _ => rfl)
  have secondMarginalEntropy :
      shannonEntropy
          (marginal (fun value : Left × Hidden =>
            mass (value.2, reindex value.1))) =
        shannonEntropy
          (marginal (fun value : Right × Hidden => mass (value.2, value.1))) := by
    exact entropy_reindex reindex
      (marginal (fun value : Right × Hidden => mass (value.2, value.1)))
  have jointEntropy :
      shannonEntropy (fun value : Hidden × Left =>
          mass (value.1, reindex value.2)) = shannonEntropy mass := by
    exact entropy_reindex reindexJoint mass
  rw [mutual_information_eq_entropy_sub, mutual_information_eq_entropy_sub,
    firstMarginal, secondMarginalEntropy, jointEntropy]
  · exact nonnegative
  · exact fun value => nonnegative (value.1, reindex value.2)

/-- For `S ⊆ T` and `e ∉ T`, a conditional product law on the canonical
dependent tuple over `insert e T` gives diminishing mutual-information returns.
The four displayed laws live on the exact tuple carriers over `S`,
`insert e S`, `T`, and `insert e T`; product splitting is used only through the
proved equivalences in the construction and proof. -/
theorem canonical_conditional_information_submodular
    {Index Hidden : Type*} {Output : Index -> Type*}
    [Fintype Hidden] [forall i, Fintype (Output i)]
    (S T : Finset Index) (e : Index) (subset : S ⊆ T) (fresh : e ∉ T)
    (p : Hidden × (forall i : (insert e T : Finset Index), Output i.1) -> Real)
    (hp : (forall value, 0 <= p value) /\ ∑ value, p value = 1) :
    let difference : Finset Index := T \ S
    let joinT :
        ((forall i : S, Output i.1) ×
          (forall i : difference, Output i.1)) ≃
            (forall i : T, Output i.1) := by
      let raw := Equiv.piFinsetUnion Output
        (Finset.disjoint_sdiff : Disjoint S (T \ S))
      rw [Finset.union_sdiff_of_subset subset] at raw
      exact raw
    let freshS : e ∉ S := fun member => fresh (subset member)
    let insertIndexT := Finset.subtypeInsertEquivOption fresh
    let reindexAddedT := insertIndexT.piCongrLeft'
      (fun i : (insert e T : Finset Index) => Output i.1)
    let splitAddedT := reindexAddedT.trans
      (Equiv.piOptionEquivProd
        (β := fun option : Option T => Output (insertIndexT.symm option).1))
    let joinAddedT :
        ((forall i : T, Output i.1) × Output e) ≃
          (forall i : (insert e T : Finset Index), Output i.1) :=
      (Equiv.prodComm _ _).trans splitAddedT.symm
    let insertIndexS := Finset.subtypeInsertEquivOption freshS
    let reindexAddedS := insertIndexS.piCongrLeft'
      (fun i : (insert e S : Finset Index) => Output i.1)
    let splitAddedS := reindexAddedS.trans
      (Equiv.piOptionEquivProd
        (β := fun option : Option S => Output (insertIndexS.symm option).1))
    let joinAddedS :
        ((forall i : S, Output i.1) × Output e) ≃
          (forall i : (insert e S : Finset Index), Output i.1) :=
      (Equiv.prodComm _ _).trans splitAddedS.symm
    let contextLaw :
        (((forall i : S, Output i.1) × Hidden) ×
          ((forall i : difference, Output i.1) × Output e)) -> Real :=
      fun value =>
        p (value.1.2,
          joinAddedT (joinT (value.1.1, value.2.1), value.2.2))
    let lawS : Hidden × (forall i : S, Output i.1) -> Real := fun value =>
      ∑ extra, ∑ added,
        p (value.1, joinAddedT (joinT (value.2, extra), added))
    let lawSE :
        Hidden × (forall i : (insert e S : Finset Index), Output i.1) -> Real :=
      fun value =>
        let separated := joinAddedS.symm value.2
        ∑ extra,
          p (value.1,
            joinAddedT (joinT (separated.1, extra), separated.2))
    let lawT : Hidden × (forall i : T, Output i.1) -> Real := fun value =>
      ∑ added, p (value.1, joinAddedT (value.2, added))
    (forall context, marginal contextLaw context ≠ 0 ->
      conditional contextLaw context =
        fun value : (forall i : difference, Output i.1) × Output e =>
          marginal (conditional contextLaw context) value.1 *
            marginal
              (fun swapped : Output e ×
                  (forall i : difference, Output i.1) =>
                conditional contextLaw context (swapped.2, swapped.1)) value.2) ->
      mutualInformation lawSE - mutualInformation lawS >=
        mutualInformation p - mutualInformation lawT := by
  classical
  dsimp only
  intro independent
  let difference : Finset Index := T \ S
  let joinT :
      ((forall i : S, Output i.1) ×
        (forall i : difference, Output i.1)) ≃
          (forall i : T, Output i.1) := by
    let raw := Equiv.piFinsetUnion Output
      (Finset.disjoint_sdiff : Disjoint S (T \ S))
    rw [Finset.union_sdiff_of_subset subset] at raw
    exact raw
  have freshS : e ∉ S := fun member => fresh (subset member)
  let insertIndexT := Finset.subtypeInsertEquivOption fresh
  let reindexAddedT := insertIndexT.piCongrLeft'
    (fun i : (insert e T : Finset Index) => Output i.1)
  let splitAddedT := reindexAddedT.trans
    (Equiv.piOptionEquivProd
      (β := fun option : Option T => Output (insertIndexT.symm option).1))
  let joinAddedT :
      ((forall i : T, Output i.1) × Output e) ≃
        (forall i : (insert e T : Finset Index), Output i.1) :=
    (Equiv.prodComm _ _).trans splitAddedT.symm
  let insertIndexS := Finset.subtypeInsertEquivOption freshS
  let reindexAddedS := insertIndexS.piCongrLeft'
    (fun i : (insert e S : Finset Index) => Output i.1)
  let splitAddedS := reindexAddedS.trans
    (Equiv.piOptionEquivProd
      (β := fun option : Option S => Output (insertIndexS.symm option).1))
  let joinAddedS :
      ((forall i : S, Output i.1) × Output e) ≃
        (forall i : (insert e S : Finset Index), Output i.1) :=
    (Equiv.prodComm _ _).trans splitAddedS.symm
  let contextLaw :
      (((forall i : S, Output i.1) × Hidden) ×
        ((forall i : difference, Output i.1) × Output e)) -> Real :=
    fun value =>
      p (value.1.2,
        joinAddedT (joinT (value.1.1, value.2.1), value.2.2))
  let lawS : Hidden × (forall i : S, Output i.1) -> Real := fun value =>
    ∑ extra, ∑ added,
      p (value.1, joinAddedT (joinT (value.2, extra), added))
  let lawSE :
      Hidden × (forall i : (insert e S : Finset Index), Output i.1) -> Real :=
    fun value =>
      let separated := joinAddedS.symm value.2
      ∑ extra,
        p (value.1,
          joinAddedT (joinT (separated.1, extra), separated.2))
  let lawT : Hidden × (forall i : T, Output i.1) -> Real := fun value =>
    ∑ added, p (value.1, joinAddedT (value.2, added))
  let splitMass :
      (forall i : S, Output i.1) ×
          ((forall i : difference, Output i.1) × (Hidden × Output e)) ≃
        Hidden × (forall i : (insert e T : Finset Index), Output i.1) :=
    { toFun := fun value =>
        (value.2.2.1,
          joinAddedT (joinT (value.1, value.2.1), value.2.2.2))
      invFun := fun value =>
        let separatedT := joinAddedT.symm value.2
        let separatedSDifference := joinT.symm separatedT.1
        (separatedSDifference.1,
          (separatedSDifference.2, (value.1, separatedT.2)))
      left_inv := by
        intro value
        simp only
        rw [joinAddedT.symm_apply_apply, joinT.symm_apply_apply]
      right_inv := by
        intro value
        simp only
        rw [joinT.apply_symm_apply, joinAddedT.apply_symm_apply] }
  have splitMass_apply
      (selected : forall i : S, Output i.1)
      (extra : forall i : difference, Output i.1)
      (hidden : Hidden) (added : Output e) :
      splitMass (selected, (extra, (hidden, added))) =
        (hidden, joinAddedT (joinT (selected, extra), added)) := rfl
  let pSplit :
      (forall i : S, Output i.1) ×
          ((forall i : difference, Output i.1) × (Hidden × Output e)) -> Real :=
    fun value => p (splitMass value)
  have hpSplit :
      (forall value, 0 <= pSplit value) /\ ∑ value, pSplit value = 1 := by
    constructor
    · exact fun value => hp.1 (splitMass value)
    · rw [← hp.2]
      exact Fintype.sum_equiv splitMass _ _ (fun _ => rfl)
  have independentSplit :
      let splitContextLaw :
          (((forall i : S, Output i.1) × Hidden) ×
            ((forall i : difference, Output i.1) × Output e)) -> Real :=
        fun value =>
          pSplit (value.1.1, (value.2.1, (value.1.2, value.2.2)))
      forall context, marginal splitContextLaw context ≠ 0 ->
        conditional splitContextLaw context =
          fun value : (forall i : difference, Output i.1) × Output e =>
            marginal (conditional splitContextLaw context) value.1 *
              marginal
                (fun swapped : Output e ×
                    (forall i : difference, Output i.1) =>
                  conditional splitContextLaw context
                    (swapped.2, swapped.1)) value.2 := by
    simpa only [pSplit, splitMass_apply, contextLaw, difference] using independent
  let oldLawS : Hidden × (forall i : S, Output i.1) -> Real := fun value =>
    ∑ extra, ∑ added,
      pSplit (value.2, (extra, (value.1, added)))
  let oldLawSE :
      Hidden × ((forall i : S, Output i.1) × Output e) -> Real := fun value =>
    ∑ extra, pSplit (value.2.1, (extra, (value.1, value.2.2)))
  let oldLawT :
      Hidden × ((forall i : S, Output i.1) ×
        (forall i : difference, Output i.1)) -> Real := fun value =>
    ∑ added, pSplit (value.2.1, (value.2.2, (value.1, added)))
  let oldLawTE :
      Hidden × (((forall i : S, Output i.1) ×
        (forall i : difference, Output i.1)) × Output e) -> Real := fun value =>
    pSplit (value.2.1.1, (value.2.1.2, (value.1, value.2.2)))
  have core :
      mutualInformation oldLawSE - mutualInformation oldLawS >=
        mutualInformation oldLawTE - mutualInformation oldLawT := by
    simpa only [oldLawS, oldLawSE, oldLawT, oldLawTE] using
      conditional_information_diminishes_of_product_slices
        pSplit hpSplit independentSplit
  have lawSIdentity : oldLawS = lawS := by
    rfl
  have lawSENonnegative : forall value, 0 <= lawSE value := by
    intro value
    exact Finset.sum_nonneg fun extra _ => hp.1 _
  have lawSEIdentity : mutualInformation oldLawSE = mutualInformation lawSE := by
    have reindexed := mutual_information_reindex_right
      joinAddedS lawSE lawSENonnegative
    simpa only [oldLawSE, lawSE, pSplit, splitMass_apply,
      joinAddedS.symm_apply_apply] using reindexed
  have lawTNonnegative : forall value, 0 <= lawT value := by
    intro value
    exact Finset.sum_nonneg fun added _ => hp.1 _
  have lawTIdentity : mutualInformation oldLawT = mutualInformation lawT := by
    have reindexed := mutual_information_reindex_right joinT lawT lawTNonnegative
    simpa only [oldLawT, lawT, pSplit, splitMass_apply] using reindexed
  let joinFull :
      (((forall i : S, Output i.1) ×
        (forall i : difference, Output i.1)) × Output e) ≃
          (forall i : (insert e T : Finset Index), Output i.1) :=
    (joinT.prodCongr (Equiv.refl (Output e))).trans joinAddedT
  have joinFull_apply
      (value : ((forall i : S, Output i.1) ×
        (forall i : difference, Output i.1)) × Output e) :
      joinFull value = joinAddedT (joinT value.1, value.2) := rfl
  have lawTEIdentity : mutualInformation oldLawTE = mutualInformation p := by
    have reindexed := mutual_information_reindex_right joinFull p hp.1
    simpa only [oldLawTE, pSplit, splitMass_apply, joinFull_apply] using reindexed
  rw [lawSIdentity, lawSEIdentity, lawTIdentity, lawTEIdentity] at core
  exact core

#print axioms canonical_conditional_information_submodular

end D5.S3.Entropy.Submodularity.CanonicalConditionalInformationSubmodularity
