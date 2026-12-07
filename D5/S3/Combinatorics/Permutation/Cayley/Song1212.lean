/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1212
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1212
   mirror-E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Two natural moves and positive runs for 1212 avoidance. -/

import D5.S3.Combinatorics.Permutation.Cayley.Song1212Series
import D5.S3.Combinatorics.Permutation.CayleyWords.PrimitiveDerivative
import Mathlib.Order.Hom.Set
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Order.Hom.WithTopBot


/-!
# Song's Problem 10.3

Sebastian Song, *Length - four pattern avoidance in Cayley permutations via
combinatorial species*, arXiv:2612.04388v1, §10.2, p. 21, Problem 10.3 asks
to determine the primitive 1212-avoiders and deduce the general avoiders via
equation (25). These equivalences use the orders induced on the old positions
and the run starts, and commute with increasing bijections of positions.
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1212

universe u v
variable {U : Type u} {V : Type v} [LinearOrder U] [LinearOrder V]

/-- Surjective words on any ordered set of positions, with exact alphabet `Fin k`. -/
abbrev GeneralOn (U : Type*) [LinearOrder U] (k : ℕ) :=
  {w : CayPrim.Cut.SurjWord U (Fin k) // Avoids w.val}

/-- The primitive condition is imposed on covers of the given order.
For the positive species we use a nonempty chain. -/
abbrev AugmentedOn (U : Type*) [LinearOrder U] (k : ℕ) :=
  {w : CayPrim.Cut.SurjWord U (Fin k) // Avoids w.val ∧ NoFlats w.val}

private def transportSurj {k : ℕ} (e : U ≃o V) :
    CayPrim.Cut.SurjWord U (Fin k) ≃ CayPrim.Cut.SurjWord V (Fin k) where
  toFun w := ⟨w.val ∘ e.symm, w.prop.comp e.symm.surjective⟩
  invFun w := ⟨w.val ∘ e, w.prop.comp e.surjective⟩
  left_inv w := Subtype.ext (funext fun i => congrArg w.val (e.symm_apply_apply i))
  right_inv w := Subtype.ext (funext fun i => congrArg w.val (e.apply_symm_apply i))

/-- Increasing relabeling of a general avoider. -/
def transportGeneral {k : ℕ} (e : U ≃o V) : GeneralOn U k ≃ GeneralOn V k :=
  (transportSurj e).subtypeEquiv fun w =>
    (avoids_comp_iff w.val _ e.symm.monotone e.symm.surjective).symm

/-- Increasing relabeling of a primitive or empty avoider. -/
def transportAugmented {k : ℕ} (e : U ≃o V) : AugmentedOn U k ≃ AugmentedOn V k :=
  (transportSurj e).subtypeEquiv (fun w => by
    change (Avoids w.val ∧ NoFlats w.val) ↔
      (Avoids (w.val ∘ e.symm) ∧ NoFlats (w.val ∘ e.symm))
    refine and_congr (avoids_comp_iff _ _ e.symm.monotone e.symm.surjective).symm ?_
    constructor
    · intro h i j hij
      exact h ((apply_covBy_apply_iff e.symm).2 hij)
    · intro h i j hij hEq
      exact h ((apply_covBy_apply_iff e).2 hij) (by simpa using hEq))

private noncomputable def labels (U : Type*) [LinearOrder U] [Fintype U] :
    Fin (Fintype.card U) ≃o U :=
  Fintype.orderIsoFinOfCardEq U rfl

private theorem labels_transport [Fintype U] [Fintype V] (e : U ≃o V) :
    ((Fin.castOrderIso (Fintype.card_congr e.toEquiv)).trans (labels V)).trans e.symm = labels U :=
  Subsingleton.elim _ _

/-- The rank description of moves for a chain of degree `n`. -/
abbrev ChainParts (n k : ℕ) :=
  Σ s : PositiveCut n, MoveParts (n - s.val.val) s.val.val k (first s.prop)

/-- Deletion and reconstruction on an arbitrary chain. Since the output has
a minimum, the exact output alphabet is `Fin (k + 1)`. -/
noncomputable def decomposeOn (U : Type*) [LinearOrder U] [Fintype U] (k : ℕ) :
    AugmentedOn U (k + 1) ≃ ChainParts (Fintype.card U) k :=
  (transportAugmented (labels U).symm).trans decompose

/-- Relabel the ranked move data by retaining every position's order rank. -/
def transportParts [Fintype U] [Fintype V] {k : ℕ} (e : U ≃o V) :
    ChainParts (Fintype.card U) k ≃ ChainParts (Fintype.card V) k :=
  Equiv.cast (congrArg (fun n => ChainParts n k) (Fintype.card_congr e.toEquiv))

private theorem decompose_natural_rank {n m k : ℕ} (h : n = m) (w : Augmented n (k + 1)) :
    decompose (transportAugmented (Fin.castOrderIso h) w) =
      Equiv.cast (congrArg (fun q => ChainParts q k) h) (decompose w) := by
  subst m
  rfl

/-- Minimum deletion and the two inverse moves commute with increasing
bijections of the ambient chain. -/
theorem decompose_natural [Fintype U] [Fintype V] (e : U ≃o V) (k : ℕ)
    (w : AugmentedOn U (k + 1)) :
    decomposeOn V k (transportAugmented e w) =
      transportParts e (decomposeOn U k w) := by
  let h := Fintype.card_congr e.toEquiv
  have he : transportAugmented (labels V).symm (transportAugmented e w) =
      transportAugmented (Fin.castOrderIso h) (transportAugmented (labels U).symm w) := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change w.val.val (e.symm (labels V i)) = w.val.val (labels U ((Fin.castOrderIso h).symm i))
    apply congrArg w.val.val
    have hz := DFunLike.congr_fun (labels_transport e) ((Fin.castOrderIso h).symm i)
    simpa only [OrderIso.trans_apply, OrderIso.apply_symm_apply] using hz
  exact (congrArg decompose he).trans
    (decompose_natural_rank h (transportAugmented (labels U).symm w))

/-- The run-start subset carries a primitive derivative on its induced order.
The complement admits exactly one set structure. -/
abbrev DerivativeParts (U : Type*) [LinearOrder U] (k : ℕ) :=
  Σ S : Finset U, AugmentedOn (WithBot (↥S)) k

private noncomputable def derivativeLabels (U : Type*) [LinearOrder U] [Fintype U] :
    Fin (Fintype.card U + 1) ≃o WithBot U :=
  Fintype.orderIsoFinOfCardEq _ Fintype.card_option

private noncomputable def subsetLabels {m : ℕ} (T : Finset U) (h : T.card = m) :
    Fin (m + 1) ≃o WithBot (↥T) :=
  Fintype.orderIsoFinOfCardEq (WithBot (↥T)) (by
    change Fintype.card (Option (↥T)) = m + 1
    rw [Fintype.card_option, Fintype.card_coe, h])

private noncomputable def shellAt {n : ℕ} (e : Fin n ≃o U) (k : ℕ) :
    RunData n k ≃ DerivativeParts U k :=
  Equiv.sigmaCongr e.toEquiv.finsetCongr
    (fun S => transportAugmented (subsetLabels (S.map e.toEquiv.toEmbedding) (Finset.card_map _)))

private noncomputable def derivativeAt {n k : ℕ} (e : Fin n ≃o U)
    (r : Fin (n + 1) ≃o WithBot U) : GeneralOn (WithBot U) k ≃ DerivativeParts U k :=
  (transportGeneral r.symm).trans ((runsEquiv n k).trans (shellAt e k))

/-- The derivative form of (25) on the original chain of ordinary positions.
The new minimum position of the derivative belongs to the first run. -/
noncomputable def derivativeOn (U : Type*) [LinearOrder U] [Fintype U] (k : ℕ) :
    GeneralOn (WithBot U) k ≃ DerivativeParts U k :=
  derivativeAt (labels U) (derivativeLabels U)

private def relabelSubset (e : U ≃o V) (S : Finset U) :
    (↥S) ≃o (↥(S.map e.toEquiv.toEmbedding)) where
  toFun x := ⟨e x.val, Finset.mem_map.mpr ⟨x.val, x.prop, rfl⟩⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp y.prop
    have hy : e x = y.val := he
    rw [← hy, e.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff'

/-- Move each run-start label and the primitive derivative it carries. -/
def transportDerivativeParts [Fintype U] [Fintype V] {k : ℕ} (e : U ≃o V)
    (x : DerivativeParts U k) : DerivativeParts V k :=
  ⟨x.1.map e.toEquiv.toEmbedding, transportAugmented (relabelSubset e x.1).withBotCongr x.2⟩

private theorem transportAugmented_comp {X : Type*} [LinearOrder X] {k : ℕ}
    (e : U ≃o V) (f : V ≃o X) (w : AugmentedOn U k) :
    transportAugmented f (transportAugmented e w) = transportAugmented (e.trans f) w := rfl

private theorem derivativeAt_cast {n m k : ℕ} (h : n = m)
    (e : Fin n ≃o U) (r : Fin (n + 1) ≃o WithBot U)
    (e' : Fin m ≃o U) (r' : Fin (m + 1) ≃o WithBot U) (w : GeneralOn (WithBot U) k) :
    derivativeAt e r w = derivativeAt e' r' w := by
  subst m
  rw [Subsingleton.elim e e', Subsingleton.elim r r']

private theorem same_subset_word {n k : ℕ} {S T : Finset V} (h : S = T)
    (i : Fin n ≃o WithBot (↥S)) (j : Fin n ≃o WithBot (↥T)) (w : Augmented n k) :
    (⟨S, transportAugmented i w⟩ : DerivativeParts V k) =
      ⟨T, transportAugmented j w⟩ := by
  subst T
  rw [Subsingleton.elim i j]

private theorem shellAt_natural {n k : ℕ} [Fintype U] [Fintype V] (e : U ≃o V)
    (i : Fin n ≃o U) (x : RunData n k) :
    shellAt (i.trans e) k x = transportDerivativeParts e (shellAt i k x) := by
  rcases x with ⟨S, w⟩
  let T := S.map i.toEquiv.toEmbedding
  let T' := S.map (i.trans e).toEquiv.toEmbedding
  let q : Fin (S.card + 1) ≃o WithBot (↥T) := subsetLabels T (Finset.card_map _)
  let q' : Fin (S.card + 1) ≃o WithBot (↥T') := subsetLabels T' (Finset.card_map _)
  change (⟨T', transportAugmented q' w⟩ : DerivativeParts V k) =
    ⟨T.map e.toEquiv.toEmbedding,
      transportAugmented (relabelSubset e T).withBotCongr (transportAugmented q w)⟩
  rw [transportAugmented_comp]
  apply same_subset_word
  change S.map (i.toEquiv.toEmbedding.trans e.toEquiv.toEmbedding) =
    (S.map i.toEquiv.toEmbedding).map e.toEquiv.toEmbedding
  exact (Finset.map_map _ _ _).symm

/-- Run contraction, including its choice of ordinary starts and the primitive
derivative on them, is natural under increasing relabeling. -/
theorem derivative_natural [Fintype U] [Fintype V] (e : U ≃o V) (k : ℕ)
    (w : GeneralOn (WithBot U) k) :
    derivativeOn V k (transportGeneral e.withBotCongr w) =
      transportDerivativeParts e (derivativeOn U k w) := by
  let i := labels U
  let r := derivativeLabels U
  have hdeg := Fintype.card_congr e.toEquiv
  have he := derivativeAt_cast hdeg.symm (labels V) (derivativeLabels V)
    (i.trans e) (r.trans e.withBotCongr) (transportGeneral e.withBotCongr w)
  change derivativeOn V k (transportGeneral e.withBotCongr w) = _ at he
  rw [he]
  have hw : transportGeneral (r.trans e.withBotCongr).symm (transportGeneral e.withBotCongr w) =
      transportGeneral r.symm w := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change w.val.val (e.withBotCongr.symm (e.withBotCongr (r x))) = w.val.val (r x)
    rw [OrderIso.symm_apply_apply]
  exact (congrArg (fun z => shellAt (i.trans e) k (runsEquiv _ k z)) hw).trans
    (shellAt_natural e i (runsEquiv _ k (transportGeneral r.symm w)))


/-- The finite-chain families in Song's Problem 10.3. The first determines the
positive primitive species by the gap and split moves. The second gives its
general species by (25), with the zero degree supplied by the unique empty word. -/
theorem result :
    (∃ eliminate : (U : Type u) → [LinearOrder U] → [Fintype U] → (k : ℕ) →
        AugmentedOn U (k + 1) ≃ ChainParts (Fintype.card U) k,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (k : ℕ) (w : AugmentedOn U (k + 1)),
        eliminate V k (transportAugmented e w) = transportParts e (eliminate U k w)) ∧
    (∃ runs : (U : Type u) → [LinearOrder U] → [Fintype U] → (k : ℕ) →
        GeneralOn (WithBot U) k ≃ DerivativeParts U k,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (k : ℕ) (w : GeneralOn (WithBot U) k),
        runs V k (transportGeneral e.withBotCongr w) =
          transportDerivativeParts e (runs U k w)) ∧
    generalCount 0 = 1 := by
  exact ⟨⟨decomposeOn, fun _ _ _ _ _ _ => decompose_natural⟩,
    ⟨derivativeOn, fun _ _ _ _ _ _ => derivative_natural⟩, general_count_zero⟩

end D5.S3.Combinatorics.Permutation.Cayley.Song1212
