/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/HookCoefficients
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/HookCoefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: The distinguished block reduces the hook coefficient to alternating sums over subsets. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.NonhookSigns
import Mathlib.Data.Finset.Powerset
import D5.S3.Combinatorics.Partitions.AlternatingStirling

/-! The distinguished block reduces the hook coefficient to alternating sums over subsets. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators

/-- The signed partial sum of ordered set-partition counts in the hook case. -/
def hookSum (v K : ℕ) : ℚ :=
  ∑ j ∈ range (K + 1), (-1 : ℚ) ^ j *
    (j.factorial : ℚ) * (Nat.stirlingSecond v j : ℚ)

private theorem ordinary_weight_one {a b : ℕ} (s : Setoid (Option (Fin b)))
    (hs : ¬ hasOrdinaryNonsingleton s) (c : Quotient s) (hc : c ≠ Quotient.mk s none) :
    partitionWeights s (starWeight a b) c = 1 := by
  classical
  have hle : Fintype.card (Block s c) ≤ 1 := by
    by_contra! h
    exact hs ⟨c,hc,h⟩
  have hn : Nonempty (Block s c) := by
    obtain ⟨i,hi⟩ := Quotient.mk_surjective c
    exact ⟨⟨i,hi⟩⟩
  have hcard : Fintype.card (Block s c) = 1 := le_antisymm hle Fintype.card_pos
  unfold partitionWeights
  rw [Finset.sum_subtype (p := fun i : Option (Fin b) => Quotient.mk s i = c)
    (Finset.univ.filter (fun i => Quotient.mk s i = c)) (fun _ => by simp)]
  calc
    (∑ i : Block s c, starWeight a b i.1) = ∑ _ : Block s c, 1 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases i with ⟨i,hi⟩
      cases i with
      | none => exact (hc hi.symm).elim
      | some j => rfl
    _ = 1 := by simp [hcard]

private theorem coarseParts_hook_of_singletons {a b : ℕ} (s : Setoid (Option (Fin b)))
    (hs : ¬ hasOrdinaryNonsingleton s) :
    ((coarseParts s (starWeight a b)).filter (fun i => 1 < i)).card ≤ 1 := by
  unfold coarseParts
  rw [Multiset.filter_map, Multiset.card_map]
  let z := Quotient.mk s (none : Option (Fin b))
  have hsub : (Finset.univ.filter (fun c : Quotient s => 1 < partitionWeights s (starWeight a b) c)) ⊆
      ({z} : Finset (Quotient s)) := by
    intro c hc
    by_contra h
    have hn : c ≠ z := by simpa using h
    have he := (Finset.mem_filter.mp hc).2
    rw [ordinary_weight_one s hs c hn] at he
    omega
  have hcard := Finset.card_le_card hsub
  unfold Finset.card Finset.filter at hcard
  simpa using hcard

theorem weightedHookCoefficient_zero {n : ℕ} (a b L : ℕ) (p : n.Partition)
    (hp : 2 ≤ (p.parts.filter (fun i => 1 < i)).card) :
    weightedHookCoefficient a b L p = 0 := by
  unfold weightedHookCoefficient
  apply Finset.sum_eq_zero
  intro s _
  apply ite_eq_right
  intro hs
  have hh := coarseParts_hook_of_singletons (a := a) s hs.2
  rw [hs.1] at hh
  omega

/-- Group the subsets by their cardinality. The upper bound comes from all
subsets of that size, and the full set occurs once. -/
theorem hook_nonneg_of_subset_family
    {ι : Type*} (s : Finset ι) (F : Finset (Finset ι))
    (hF : ∀ u ∈ F, u ⊆ s) (hs : s ∈ F) (K : ℕ) (hK : K < s.card) :
    0 ≤ (-1 : ℚ) ^ K * ∑ u ∈ F, hookSum u.card K := by
  classical
  let a : ℕ → ℚ := fun v => ((F.filter fun u => u.card = v).card : ℚ)
  have ha (v : ℕ) (_ : v ≤ s.card) : 0 ≤ a v := by dsimp [a]; positivity
  have hub (v : ℕ) (_ : v ≤ s.card) : a v ≤ (s.card.choose v : ℚ) := by
    dsimp [a]
    exact_mod_cast (show (F.filter fun u => u.card = v).card ≤ s.card.choose v from by
      rw [← Finset.card_powersetCard]
      apply Finset.card_le_card
      intro u hu
      exact Finset.mem_powersetCard.mpr ⟨hF u (Finset.mem_filter.mp hu).1,
        (Finset.mem_filter.mp hu).2⟩)
  have htop : a s.card = 1 := by
    have h : F.filter (fun u => u.card = s.card) = {s} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hu, hc⟩ => Finset.eq_of_subset_of_card_le (hF u hu) (by rw [hc]),
        fun h => by subst u; exact ⟨hs, rfl⟩⟩
    simp [a, h]
  have he : ∑ u ∈ F, hookSum u.card K = ∑ v ∈ range (s.card + 1), a v * hookSum v K := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
      (t := range (s.card + 1))
      (fun u hu => Finset.mem_range_succ_iff.mpr (Finset.card_le_card (hF u hu)))
      (fun u => hookSum u.card K)]
    apply Finset.sum_congr rfl
    intro v _
    have hcongr : ∑ u ∈ F.filter (fun u => u.card = v), hookSum u.card K =
        ∑ _ ∈ F.filter (fun u => u.card = v), hookSum v K :=
      Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [he]
  simpa only [hookSum, D5.S3.Combinatorics.Partitions.AlternatingStirling.T, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] using
    (D5.S3.Combinatorics.Partitions.AlternatingStirling.bounded_alternating_stirling_sum (A := ℚ) hK a ha hub htop)


end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def noneSingleton (r : Setoid (Option α)) : Prop := ∀ i : α, ¬ r.r none (some i)

omit [Fintype α] in
private theorem noneSingleton_insert (r : Setoid α) (c : Option (Quotient r)) :
    noneSingleton (insertIntoPartition r c) ↔ c = none := by
  cases c with
  | none =>
    exact ⟨fun _ => rfl, fun _ _ h => by
      change (none : Option (Quotient r)) = some _ at h
      contradiction⟩
  | some q =>
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective q
    exact ⟨fun h => (h i rfl).elim, fun h => by contradiction⟩

private theorem signed_partitionCount_cutoff (K : ℕ) :
    (∑ r : Setoid α, if Fintype.card (Quotient r) ≤ K then
        (-1 : ℚ) ^ Fintype.card (Quotient r) * (Fintype.card (Quotient r)).factorial else 0) =
      hookSum (Fintype.card α) K := by
  rw [← Finset.sum_filter]
  have hf : (Finset.univ : Finset (Setoid α)).filter (fun r => Fintype.card (Quotient r) ≤ K) =
      Finset.univ.filter (fun r => Fintype.card (Quotient r) ∈ range (K + 1)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range_succ_iff]
  rw [hf, ← Finset.sum_fiberwise_eq_sum_filter (s := Finset.univ) (t := range (K + 1))
    (g := fun r : Setoid α => Fintype.card (Quotient r))]
  unfold hookSum
  apply Finset.sum_congr rfl
  intro j _
  have he :
      (∑ r ∈ (Finset.univ : Finset (Setoid α)).filter (fun r => Fintype.card (Quotient r) = j),
        (-1 : ℚ) ^ Fintype.card (Quotient r) * (Fintype.card (Quotient r)).factorial) =
      ∑ _ ∈ (Finset.univ : Finset (Setoid α)).filter (fun r => Fintype.card (Quotient r) = j),
        (-1 : ℚ) ^ j * (j.factorial : ℚ) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [(Finset.mem_filter.mp hr).2]
  rw [he, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ : Finset (Setoid α)).filter
    (fun r => Fintype.card (Quotient r) = j)).card = Nat.stirlingSecond (Fintype.card α) j := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact partitionCount_eq_stirlingSecond j
  rw [hc]
  ring

/-- The actual signed refinement sum in a distinguished block with its center
forced to remain singleton is the alternating Stirling sum from Pro53. -/
theorem distinguishedBlock_cutoff_eq_hookSum (K : ℕ) :
    (∑ r : Setoid (Option α), if noneSingleton r ∧ extraBlocks r ≤ K then
      localSignedWeight r else 0) = hookSum (Fintype.card α) K := by
  rw [← (optionPartitionEquiv (α := α)).sum_comp, Fintype.sum_sigma]
  rw [← signed_partitionCount_cutoff K]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_option]
  have hnone : noneSingleton (insertIntoPartition r none) := (noneSingleton_insert r _).mpr rfl
  have hextra : extraBlocks (insertIntoPartition r none) = Fintype.card (Quotient r) := by
    rw [extraBlocks, singletonInsertion_card]
    omega
  have hsome (q : Quotient r) : ¬ noneSingleton (insertIntoPartition r (some q)) :=
    fun h => by have hh := (noneSingleton_insert r _).mp h; contradiction
  change (if noneSingleton (insertIntoPartition r none) ∧ extraBlocks (insertIntoPartition r none) ≤ K then
      localSignedWeight (insertIntoPartition r none) else 0) +
    (∑ q : Quotient r, if noneSingleton (insertIntoPartition r (some q)) ∧
      extraBlocks (insertIntoPartition r (some q)) ≤ K then
        localSignedWeight (insertIntoPartition r (some q)) else 0) = _
  simp [localSignedWeight, hnone, hextra, hsome]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

def SingletonAt {α : Type*} (r : Setoid α) (a : α) : Prop :=
  ∀ i, i ≠ a → ¬ r.r a i

/-- The distinguished block count is invariant under the choice of names
of its center and leaves. -/
theorem singletonAt_cutoff_eq_hookSum {α : Type*} [Fintype α] (a : α) (K : ℕ) :
    (∑ r : Setoid α, if SingletonAt r a ∧ extraBlocks r ≤ K then localSignedWeight r else 0) =
      hookSum (Fintype.card α - 1) K := by
  let e := Equiv.optionSubtypeNe a
  have hc : Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
    have h := Fintype.card_congr e
    rw [Fintype.card_option] at h
    omega
  rw [← hc, ← distinguishedBlock_cutoff_eq_hookSum K]
  symm
  apply Fintype.sum_equiv (transportSetoid e)
  intro r
  have h : noneSingleton r ↔ SingletonAt (transportSetoid e r) a := by
    constructor
    · intro hn j hj
      change ¬ r.r (e.symm a) (e.symm j)
      rw [Equiv.optionSubtypeNe_symm_self, Equiv.optionSubtypeNe_symm_of_ne hj]
      exact hn ⟨j,hj⟩
    · intro hs j
      have h' := hs j.1 j.2
      change ¬ r.r (e.symm a) (e.symm j.1) at h'
      rw [Equiv.optionSubtypeNe_symm_self, Equiv.optionSubtypeNe_symm_of_ne j.2] at h'
      exact h'
  have hw : extraBlocks r = extraBlocks (transportSetoid e r) := by
    unfold extraBlocks
    rw [Fintype.card_congr (transportQuotient e r)]
  rw [h, hw]
  unfold localSignedWeight
  rw [hw]

private theorem normalBlock_card_one {b : ℕ} (s : Setoid (Option (Fin b)))
    (hs : ¬ hasOrdinaryNonsingleton s) (c : Quotient s) (hc : c ≠ Quotient.mk s none) :
    Fintype.card (Block s c) = 1 := by
  obtain ⟨i,hi⟩ := Quotient.mk_surjective c
  have hn : Nonempty (Block s c) := ⟨⟨i,hi⟩⟩
  exact le_antisymm (by by_contra! h; exact hs ⟨c,hc,h⟩) Fintype.card_pos

private theorem oneBlock_extra {α : Type*} [Fintype α] (h : Fintype.card α = 1)
    (r : Setoid α) : extraBlocks r = 0 := by
  have hle := Fintype.card_le_of_surjective (Quotient.mk r) Quotient.mk_surjective
  unfold extraBlocks
  omega

private theorem centerCondition_assembled {b : ℕ} (s : Setoid (Option (Fin b)))
    (f : (c : Quotient s) → Setoid (Block s c)) :
    singletonCenter (assembleRefinement s f) ↔ SingletonAt (f (Quotient.mk s none)) ⟨none,rfl⟩ := by
  let c := Quotient.mk s (none : Option (Fin b))
  have hf := congrFun ((refinementEquiv s).apply_symm_apply f) c
  change onBlock (assembleRefinement s f) s c = f c at hf
  rw [← hf]
  constructor
  · intro h x hx
    rcases x with ⟨i,hi⟩
    cases i with
    | none => exact (hx (Subtype.ext rfl)).elim
    | some i => exact h i
  · intro h i hi
    have hr : Refines (assembleRefinement s f) s := ((refinementEquiv s).symm f).2
    have hc : Quotient.mk s (some i) = c := (Quotient.sound (hr _ _ hi)).symm
    exact h (⟨some i,hc⟩ : Block s c) (by intro h; have h' := congrArg Subtype.val h; contradiction) hi

/-- At a coarse hook partition, the contribution is exactly the distinguished
block's alternating Stirling sum. -/
theorem coarseHook_eq_hookSum {b : ℕ} (s : Setoid (Option (Fin b)))
    (hs : ¬ hasOrdinaryNonsingleton s) (L : ℕ) (hL : Fintype.card (Quotient s) ≤ L) :
    allowedRefinementSum s singletonCenter L =
      hookSum (Fintype.card (Block s (Quotient.mk s none)) - 1)
        (L - Fintype.card (Quotient s)) := by
  let c := Quotient.mk s (none : Option (Fin b))
  let center : Block s c := ⟨none,rfl⟩
  let Y : Quotient s → Type := fun j => Setoid (Block s j)
  have hsub (j : Quotient s) (hj : j ≠ c) : Subsingleton (Y j) := by
    have hb : Subsingleton (Block s j) :=
      Fintype.card_le_one_iff_subsingleton.mp (normalBlock_card_one s hs j hj).le
    exact ⟨fun _ _ => Setoid.ext fun x y => by rw [hb.elim y x]; simp⟩
  let e : ((j : Quotient s) → Y j) ≃ Y c :=
    { toFun := fun f => f c
      invFun := fun a => (Equiv.piSplitAt c Y).symm (a, fun _ => Setoid.ker id)
      left_inv := fun f => by
        apply (Equiv.piSplitAt c Y).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext rfl (funext fun j => (hsub j.1 j.2).elim _ _)
      right_inv := fun a => congrArg Prod.fst ((Equiv.piSplitAt c Y).apply_symm_apply
        (a, fun _ => Setoid.ker id)) }
  rw [← singletonAt_cutoff_eq_hookSum center (L - Fintype.card (Quotient s))]
  unfold allowedRefinementSum
  apply Fintype.sum_equiv ((refinementEquiv s).trans e)
  intro r
  let f := refinementEquiv s r
  have hEq : assembleRefinement s f = r.1 := congrArg Subtype.val ((refinementEquiv s).symm_apply_apply r)
  change (if singletonCenter r.1 ∧ Fintype.card (Quotient r.1) ≤ L then refinementWeight r.1 s else 0) =
    (if SingletonAt (f c) center ∧ extraBlocks (f c) ≤ L - Fintype.card (Quotient s) then
      localSignedWeight (f c) else 0)
  rw [← hEq, centerCondition_assembled, refine_card_extras, assemble_weight]
  have hextra : (∑ j, extraBlocks (f j)) = extraBlocks (f c) := by
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    intro j _ hj
    exact oneBlock_extra (normalBlock_card_one s hs j hj) (f j)
  have hprod : (∏ j, localSignedWeight (f j)) = localSignedWeight (f c) := by
    apply Finset.prod_eq_single_of_mem _ (Finset.mem_univ _)
    intro j _ hj
    simp [localSignedWeight, oneBlock_extra (normalBlock_card_one s hs j hj) (f j)]
  rw [hextra, hprod]
  have hc : Fintype.card (Quotient s) + extraBlocks (f c) ≤ L ↔
      extraBlocks (f c) ≤ L - Fintype.card (Quotient s) := by omega
  simp only [hc]
  rfl


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {b : ℕ}

def outsideLeaves (s : Setoid (Option (Fin b))) : Finset (Fin b) :=
  Finset.univ.filter (fun i => ¬ s.r none (some i))

def hookLabel (E : Finset (Fin b)) : Option (Fin b) → Option E
  | none => none
  | some i => if h : i ∈ E then some ⟨i,h⟩ else none

def hookSetoid (E : Finset (Fin b)) : Setoid (Option (Fin b)) := Setoid.ker (hookLabel E)

private theorem hookLabel_surjective (E : Finset (Fin b)) : Function.Surjective (hookLabel E) := by
  intro x
  cases x with
  | none => exact ⟨none, rfl⟩
  | some i => exact ⟨some i.1, by simp [hookLabel, i.2]⟩

private def hookQuotientEquiv (E : Finset (Fin b)) : Quotient (hookSetoid E) ≃ Option E := by
  let f : Quotient (hookSetoid E) → Option E := Quotient.lift (hookLabel E) (fun _ _ h => h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
    exact Quotient.sound h
  · intro o
    obtain ⟨i,rfl⟩ := hookLabel_surjective E o
    exact ⟨Quotient.mk _ i, rfl⟩

private theorem hookLabel_eq_some {E : Finset (Fin b)} {i : Option (Fin b)} {j : E} :
    hookLabel E i = some j → i = some j.val := by
  intro h
  cases i with
  | none => contradiction
  | some i =>
    by_cases hi : i ∈ E
    · simp only [hookLabel, dite_eq_left hi, Option.some.injEq] at h
      exact congrArg some (congrArg Subtype.val h)
    · simp [hookLabel, hi] at h

private theorem hookSetoid_has_no_ordinary (E : Finset (Fin b)) :
    ¬ hasOrdinaryNonsingleton (hookSetoid E) := by
  rintro ⟨c,hc,hcard⟩
  let e := hookQuotientEquiv E
  have hn : e c ≠ none := fun h => hc (e.injective (h.trans (show e (Quotient.mk (hookSetoid E) none) = none from rfl).symm))
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp hn
  have hu : Subsingleton (Block (hookSetoid E) c) := ⟨fun x y => Subtype.ext (by
    have hx : hookLabel E x.val = some j := (congrArg e x.2).trans hj
    have hy : hookLabel E y.val = some j := (congrArg e y.2).trans hj
    exact (hookLabel_eq_some hx).trans (hookLabel_eq_some hy).symm)⟩
  have hle := Fintype.card_le_one_iff_subsingleton.mpr hu
  omega

private theorem outsideLeaves_hookSetoid (E : Finset (Fin b)) :
    outsideLeaves (hookSetoid E) = E := by
  ext i
  simp only [outsideLeaves, Finset.mem_filter, Finset.mem_univ, true_and]
  change (none : Option E) ≠ hookLabel E (some i) ↔ i ∈ E
  by_cases hi : i ∈ E <;> simp [hookLabel, hi]

private theorem ordinary_equal_if_related {s : Setoid (Option (Fin b))}
    (hs : ¬ hasOrdinaryNonsingleton s) {i j : Option (Fin b)}
    (hi : ¬s.r none i) (h : s.r i j) : i = j := by
  let c := Quotient.mk s i
  have hc : c ≠ Quotient.mk s none := fun he => hi (s.symm (Quotient.exact he))
  have hle : Fintype.card (Block s c) ≤ 1 := by
    by_contra! h
    exact hs ⟨c,hc,h⟩
  have hsub := Fintype.card_le_one_iff_subsingleton.mp hle
  exact congrArg Subtype.val (hsub.elim (⟨i,rfl⟩ : Block s c) ⟨j,Quotient.sound (s.symm h)⟩)

private theorem hookSetoid_outsideLeaves (s : Setoid (Option (Fin b)))
    (hs : ¬ hasOrdinaryNonsingleton s) : hookSetoid (outsideLeaves s) = s := by
  apply Setoid.ext
  intro i j
  have hnone (x : Option (Fin b)) : hookLabel (outsideLeaves s) x = none ↔ s.r none x := by
    cases x with
    | none => exact iff_of_true rfl (s.refl _)
    | some x =>
      by_cases h : s.r none (some x)
      · have hx : x ∉ outsideLeaves s := by simp [outsideLeaves, h]
        simp [hookLabel, hx, h]
      · have hx : x ∈ outsideLeaves s := by simp [outsideLeaves, h]
        simp [hookLabel, hx, h]
  change hookLabel (outsideLeaves s) i = hookLabel (outsideLeaves s) j ↔ s.r i j
  constructor
  · intro h
    cases hl : hookLabel (outsideLeaves s) i with
    | none => exact s.trans (s.symm ((hnone i).mp hl)) ((hnone j).mp (h.symm.trans hl))
    | some z =>
      rw [(hookLabel_eq_some hl).trans (hookLabel_eq_some (h.symm.trans hl)).symm]
  · intro h
    by_cases hi : s.r none i
    · rw [(hnone i).mpr hi, (hnone j).mpr (s.trans hi h)]
    · rw [ordinary_equal_if_related hs hi h]

/-- Every coarse hook partition is uniquely specified by the subset of leaves
that remain singleton outside the center block. -/
def hookSetoidEquiv (b : ℕ) :
    Finset (Fin b) ≃ {s : Setoid (Option (Fin b)) // ¬ hasOrdinaryNonsingleton s} where
  toFun E := ⟨hookSetoid E, hookSetoid_has_no_ordinary E⟩
  invFun s := outsideLeaves s.1
  left_inv := outsideLeaves_hookSetoid
  right_inv s := Subtype.ext (hookSetoid_outsideLeaves s.1 s.2)

theorem hookSetoid_blockCount (E : Finset (Fin b)) :
    Fintype.card (Quotient (hookSetoid E)) = E.card + 1 := by
  rw [Fintype.card_congr (hookQuotientEquiv E), Fintype.card_option, Fintype.card_coe]

theorem hookSetoid_centerCard (E : Finset (Fin b)) :
    Fintype.card (Block (hookSetoid E) (Quotient.mk (hookSetoid E) none)) = b - E.card + 1 := by
  let C := Block (hookSetoid E) (Quotient.mk (hookSetoid E) none)
  let R := {i : Fin b // i ∉ E}
  have hnone (i : Fin b) : hookLabel E (some i) = none ↔ i ∉ E := by
    by_cases hi : i ∈ E <;> simp [hookLabel, hi]
  let e : Option R ≃ C :=
    { toFun x := match x with
        | none => ⟨none,rfl⟩
        | some i => ⟨some i.1, Quotient.sound ((hnone i.1).mpr i.2)⟩
      invFun x := match hi : x.1 with
        | none => none
        | some i => some ⟨i, (hnone i).mp (show hookLabel E (some i) = none from hi ▸ Quotient.exact x.2)⟩
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with ⟨v,hv⟩; cases v <;> rfl }
  rw [← Fintype.card_congr e, Fintype.card_option]
  have hc : Fintype.card R = b - E.card := by
    have h := Fintype.card_congr (Equiv.sumCompl (fun i : Fin b => i ∈ E))
    rw [Fintype.card_sum, Fintype.card_fin] at h
    change Fintype.card E + Fintype.card R = b at h
    simp only [Fintype.card_coe] at h
    omega
  rw [hc]

private theorem centerWeight_eq {b a : ℕ} (s : Setoid (Option (Fin b))) :
    partitionWeights s (starWeight a b) (Quotient.mk s none) =
      a + (Fintype.card (Block s (Quotient.mk s none)) - 1) := by
  let t := (Finset.univ : Finset (Option (Fin b))).filter (fun i => Quotient.mk s i = Quotient.mk s none)
  have ht : none ∈ t := by simp [t]
  have he : t.card = Fintype.card (Block s (Quotient.mk s none)) :=
    (Fintype.card_subtype (fun i => Quotient.mk s i = Quotient.mk s none)).symm
  change (∑ i ∈ t, starWeight a b i) = _
  rw [← Finset.sum_erase_add t _ ht]
  have hrest : (∑ i ∈ t.erase none, starWeight a b i) = (t.erase none).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro i hi
    cases i with
    | none => exact (Finset.notMem_erase _ _ hi).elim
    | some i => rfl
  rw [hrest, Finset.card_erase_of_mem ht, he]
  simp [starWeight, Nat.add_comm]

/-- The coarse weights are the combined center weight and one unit for each
outside leaf. -/
theorem hookSetoid_coarseParts (a : ℕ) (E : Finset (Fin b)) :
    coarseParts (hookSetoid E) (starWeight a b) =
      (a + (b - E.card)) ::ₘ Multiset.replicate E.card 1 := by
  let s := hookSetoid E
  let c := Quotient.mk s (none : Option (Fin b))
  let u : Finset (Quotient s) := univ
  have hu : u.val = (u.erase c).val + {c} := by
    have hm : c ∈ u := Finset.mem_univ _
    rw [Finset.erase_val, add_comm, Multiset.singleton_add, Multiset.cons_erase (Finset.mem_def.mp hm)]
  change u.val.map (partitionWeights s (starWeight a b)) = _
  rw [hu, Multiset.map_add, Multiset.map_singleton, centerWeight_eq, hookSetoid_centerCard]
  have hcard : (u.erase c).card = E.card := by
    rw [Finset.card_erase_of_mem (show c ∈ u from Finset.mem_univ _), Finset.card_univ,
      hookSetoid_blockCount]
    omega
  have hrest : (u.erase c).val.map (partitionWeights s (starWeight a b)) =
      Multiset.replicate E.card 1 := by
    have hmap : ((u.erase c).val.map (partitionWeights s (starWeight a b))).card = E.card := by
      rw [Multiset.card_map]
      exact hcard
    rw [← hmap]
    apply Multiset.eq_replicate_card.mpr
    intro j hj
    obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hj
    have hm : r ∈ u.erase c := Finset.mem_def.mpr hr
    exact ordinary_weight_one s (hookSetoid_has_no_ordinary E) r (Finset.mem_erase.mp hm).1
  rw [hrest]
  rw [add_comm, Multiset.singleton_add, Nat.add_sub_cancel]

/-- The exact hook subtotal is a sum over subsets of the actual leaves.
The summand records the combined center weight and the finite cutoff. -/
theorem weightedHookCoefficient_eq_subset_sum {n : ℕ} (a b L : ℕ) (p : n.Partition) :
    weightedHookCoefficient a b L p =
      ∑ E : Finset (Fin b), if E.card + 1 ≤ L ∧
        (a + (b - E.card)) ::ₘ Multiset.replicate E.card 1 = p.parts then
          hookSum (b - E.card) (L - (E.card + 1)) else 0 := by
  unfold weightedHookCoefficient
  let f : Setoid (Option (Fin b)) → ℚ := fun s =>
    if coarseParts s (starWeight a b) = p.parts then allowedRefinementSum s singletonCenter L else 0
  have hs :
      (∑ s : Setoid (Option (Fin b)), if coarseParts s (starWeight a b) = p.parts ∧
        ¬hasOrdinaryNonsingleton s then allowedRefinementSum s singletonCenter L else 0) =
        ∑ s : {s : Setoid (Option (Fin b)) // ¬ hasOrdinaryNonsingleton s}, f s.1 := by
    rw [← Finset.sum_subtype (p := fun s : Setoid (Option (Fin b)) => ¬ hasOrdinaryNonsingleton s)
      (Finset.univ.filter (fun s : Setoid (Option (Fin b)) => ¬ hasOrdinaryNonsingleton s))
      (fun _ => by simp) f, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases he : hasOrdinaryNonsingleton s <;> simp [f, he]
  rw [hs]
  apply Fintype.sum_equiv (hookSetoidEquiv b).symm
  intro s
  let E := outsideLeaves s.1
  have he : hookSetoid E = s.1 := hookSetoid_outsideLeaves s.1 s.2
  change f s.1 = (if E.card + 1 ≤ L ∧
    (a + (b - E.card)) ::ₘ Multiset.replicate E.card 1 = p.parts then
      hookSum (b - E.card) (L - (E.card + 1)) else 0)
  rw [← he]
  unfold f
  rw [hookSetoid_coarseParts]
  by_cases hL : E.card + 1 ≤ L
  · rw [coarseHook_eq_hookSum _ (hookSetoid_has_no_ordinary E) L (by rwa [hookSetoid_blockCount]),
      hookSetoid_blockCount, hookSetoid_centerCard]
    simp [hL]
  · rw [allowedRefinementSum_zero_of_lt _ _ _ (by rw [hookSetoid_blockCount]; omega)]
    simp [hL]



end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
