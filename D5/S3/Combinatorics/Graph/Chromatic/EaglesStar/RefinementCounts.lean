/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/RefinementCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/RefinementCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: Refinement profiles give Stirling multiplicities for each coarse block. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.Coarsenings
import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.ColorPartitions
import Mathlib.Combinatorics.Enumerative.Stirling

/-! Refinement profiles give Stirling multiplicities for each coarse block. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def optionLabel (s : Setoid α) (c : Option (Quotient s)) : Option α → Option (Quotient s)
  | none => c
  | some a => some (Quotient.mk s a)

def insertIntoPartition (s : Setoid α) (c : Option (Quotient s)) : Setoid (Option α) :=
  Setoid.ker (optionLabel s c)

def restrictOption (s : Setoid (Option α)) : Setoid α :=
  { r := fun a b => s.r (some a) (some b)
    iseqv := ⟨fun i => s.refl (some i), s.symm, s.trans⟩ }

omit [Fintype α] in
theorem restrict_insertIntoPartition (s : Setoid α) (c : Option (Quotient s)) :
    restrictOption (insertIntoPartition s c) = s := by
  apply Setoid.ext
  intro i j
  change some (Quotient.mk s i) = some (Quotient.mk s j) ↔ s.r i j
  simpa only [Option.some.injEq] using
    (show Quotient.mk s i = Quotient.mk s j ↔ s.r i j from ⟨Quotient.exact, Quotient.sound⟩)

omit [Fintype α] in
private theorem insertion_injective :
    Function.Injective (fun x : Σ s : Setoid α, Option (Quotient s) => insertIntoPartition x.1 x.2) := by
  rintro ⟨s, c⟩ ⟨s', c'⟩ h
  have hs : s = s' := by
    simpa only [restrict_insertIntoPartition] using congrArg restrictOption h
  subst s'
  congr 1
  change insertIntoPartition s c = insertIntoPartition s c' at h
  have H (i : α) : c = some (Quotient.mk s i) ↔ c' = some (Quotient.mk s i) := by
    change (insertIntoPartition s c).r none (some i) ↔ (insertIntoPartition s c').r none (some i)
    rw [h]
  cases c with
  | none =>
    cases c' with
    | none => rfl
    | some c' =>
      obtain ⟨i, rfl⟩ := Quotient.mk_surjective c'
      have hh := (H i).mpr rfl
      contradiction
  | some c =>
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective c
    exact ((H i).mp rfl).symm

omit [Fintype α] in
private theorem insertion_surjective :
    Function.Surjective (fun x : Σ s : Setoid α, Option (Quotient s) => insertIntoPartition x.1 x.2) := by
  intro r
  let s := restrictOption r
  by_cases h : ∃ i, r.r none (some i)
  · obtain ⟨i, hi⟩ := h
    refine ⟨⟨s, some (Quotient.mk s i)⟩, ?_⟩
    apply Setoid.ext
    intro x y
    cases x with
    | none =>
      cases y with
      | none => exact iff_of_true rfl (r.refl none)
      | some y =>
        change some (Quotient.mk s i) = some (Quotient.mk s y) ↔ r.r none (some y)
        simp only [Option.some.injEq]
        exact ⟨fun h => r.trans hi (show s.r i y from Quotient.exact h), fun h =>
          Quotient.sound (show s.r i y from r.trans (r.symm hi) h)⟩
    | some x =>
      cases y with
      | none =>
        change some (Quotient.mk s x) = some (Quotient.mk s i) ↔ r.r (some x) none
        simp only [Option.some.injEq]
        exact ⟨fun h => r.trans (show s.r x i from Quotient.exact h) (r.symm hi), fun h =>
          Quotient.sound (show s.r x i from r.trans h hi)⟩
      | some y =>
        change some (Quotient.mk s x) = some (Quotient.mk s y) ↔ r.r (some x) (some y)
        simp only [Option.some.injEq]
        exact ⟨fun h => show s.r x y from Quotient.exact h,
          fun h => Quotient.sound (show s.r x y from h)⟩
  · refine ⟨⟨s, none⟩, ?_⟩
    apply Setoid.ext
    intro x y
    cases x with
    | none =>
      cases y with
      | none => exact iff_of_true rfl (r.refl none)
      | some y =>
        exact iff_of_false (show (none : Option (Quotient s)) ≠ some (Quotient.mk s y) by simp)
          (fun hy => h ⟨y, hy⟩)
    | some x =>
      cases y with
      | none =>
        exact iff_of_false (show some (Quotient.mk s x) ≠ (none : Option (Quotient s)) by simp)
          (fun hx => h ⟨x, r.symm hx⟩)
      | some y =>
        change some (Quotient.mk s x) = some (Quotient.mk s y) ↔ r.r (some x) (some y)
        simp only [Option.some.injEq]
        exact ⟨fun h => show s.r x y from Quotient.exact h,
          fun h => Quotient.sound (show s.r x y from h)⟩

/-- A partition of the type with one extra element comes from a partition
of the old type and either a singleton or a choice of an old block. -/
def optionPartitionEquiv : (Σ s : Setoid α, Option (Quotient s)) ≃ Setoid (Option α) :=
  Equiv.ofBijective _ ⟨insertion_injective, insertion_surjective⟩

private theorem card_quotient_ker {β γ : Type*} [Fintype β] [Fintype γ]
    (f : β → γ) (hf : Function.Surjective f) :
    Fintype.card (Quotient (Setoid.ker f)) = Fintype.card γ := by
  let g : Quotient (Setoid.ker f) → γ := Quotient.lift f (fun _ _ h => h)
  have hi : Function.Injective g := by
    intro x y h
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
    exact Quotient.sound h
  have hs : Function.Surjective g := fun y => by
    obtain ⟨i, rfl⟩ := hf y
    exact ⟨Quotient.mk _ i, rfl⟩
  exact Fintype.card_congr (Equiv.ofBijective g ⟨hi, hs⟩)

theorem singletonInsertion_card (s : Setoid α) :
    Fintype.card (Quotient (insertIntoPartition s none)) = Fintype.card (Quotient s) + 1 := by
  rw [insertIntoPartition, card_quotient_ker, Fintype.card_option]
  intro y
  cases y with
  | none => exact ⟨none, rfl⟩
  | some y =>
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective y
    exact ⟨some a, rfl⟩

theorem joinedInsertion_card (s : Setoid α) (q : Quotient s) :
    Fintype.card (Quotient (insertIntoPartition s (some q))) = Fintype.card (Quotient s) := by
  let f : Option α → Quotient s := fun x => x.elim q (Quotient.mk s)
  have h : insertIntoPartition s (some q) = Setoid.ker f := by
    apply Setoid.ext
    intro x y
    have hl (x : Option α) : optionLabel s (some q) x = some (f x) := by cases x <;> rfl
    change optionLabel s (some q) x = optionLabel s (some q) y ↔ f x = f y
    rw [hl, hl, Option.some.injEq]
  rw [h, card_quotient_ker]
  intro y
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
  exact ⟨some a, rfl⟩

def partitionCount (α : Type*) [Fintype α] (k : ℕ) : ℕ :=
  ∑ s : Setoid α, if Fintype.card (Quotient s) = k then 1 else 0

theorem partitionCount_option_succ (k : ℕ) :
    partitionCount (Option α) (k + 1) =
      (k + 1) * partitionCount α (k + 1) + partitionCount α k := by
  unfold partitionCount
  rw [← (optionPartitionEquiv (α := α)).sum_comp, Fintype.sum_sigma]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_option]
  change (if Fintype.card (Quotient (insertIntoPartition s none)) = k + 1 then 1 else 0) +
    (∑ q : Quotient s, if Fintype.card (Quotient (insertIntoPartition s (some q))) = k + 1 then 1 else 0) = _
  simp only [singletonInsertion_card, joinedInsertion_card, Nat.add_right_cancel_iff,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h : Fintype.card (Quotient s) = k + 1
  · simp [h]
  · simp [h]

private def pullSetoid {β : Type*} (e : α ≃ β) (s : Setoid β) : Setoid α :=
  { r := fun i j => s.r (e i) (e j)
    iseqv := ⟨fun _ => s.refl _, s.symm, s.trans⟩ }

def transportSetoid {β : Type*} (e : α ≃ β) : Setoid α ≃ Setoid β where
  toFun := pullSetoid e.symm
  invFun := pullSetoid e
  left_inv s := Setoid.ext fun i j => by change s.r (e.symm (e i)) (e.symm (e j)) ↔ _; simp
  right_inv s := Setoid.ext fun i j => by change s.r (e (e.symm i)) (e (e.symm j)) ↔ _; simp

def transportQuotient {β : Type*} (e : α ≃ β) (s : Setoid α) :
    Quotient s ≃ Quotient (transportSetoid e s) where
  toFun := Quotient.lift (fun i => Quotient.mk _ (e i)) (fun i j h => Quotient.sound (by
    change s.r (e.symm (e i)) (e.symm (e j))
    simpa using h))
  invFun := Quotient.lift (fun i => Quotient.mk _ (e.symm i)) (fun _ _ h => Quotient.sound h)
  left_inv x := by obtain ⟨i,rfl⟩ := Quotient.mk_surjective x; change Quotient.mk s (e.symm (e i)) = _; simp
  right_inv x := by
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    change Quotient.mk (transportSetoid e s) (e (e.symm i)) = _
    simp

theorem partitionCount_equiv {β : Type*} [Fintype β] (e : α ≃ β) (k : ℕ) :
    partitionCount α k = partitionCount β k := by
  unfold partitionCount
  apply Fintype.sum_equiv (transportSetoid e)
  intro s
  rw [Fintype.card_congr (transportQuotient e s)]

/-- The actual number of set partitions with `k` blocks is the second-kind
Stirling number on the finite vertex carrier. -/
theorem partitionCount_eq_stirlingSecond (k : ℕ) :
    partitionCount α k = Nat.stirlingSecond (Fintype.card α) k := by
  have h : ∀ n k, partitionCount (Fin n) k = Nat.stirlingSecond n k := by
    intro n
    induction n with
    | zero =>
      intro j
      unfold partitionCount
      have hs : Subsingleton (Setoid (Fin 0)) := ⟨fun _ _ => Setoid.ext fun i _ => i.elim0⟩
      let s : Setoid (Fin 0) := Setoid.ker id
      have hq : Fintype.card (Quotient s) = 0 := by
        have hl := Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective
        exact Nat.eq_zero_of_le_zero (hl.trans_eq (Fintype.card_fin 0))
      rw [Fintype.sum_subsingleton _ s, hq]
      cases j <;> simp
    | succ n ih =>
      intro j
      rw [partitionCount_equiv (finSuccEquiv n)]
      cases j with
      | zero =>
        rw [Nat.stirlingSecond_succ_zero]
        apply Finset.sum_eq_zero
        intro s _
        have hpos : 0 < Fintype.card (Quotient s) := @Fintype.card_pos _ _
          ⟨Quotient.mk s none⟩
        simp [hpos.ne']
      | succ j =>
        rw [partitionCount_option_succ, ih, ih, Nat.stirlingSecond_succ_succ]
  exact (partitionCount_equiv (Fintype.equivFin α) k).trans (h _ _)



end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def Refines (r s : Setoid α) : Prop := ∀ i j, r.r i j → s.r i j

def onBlock (r s : Setoid α) (c : Quotient s) : Setoid (Block s c) where
  r i j := r.r i.val j.val
  iseqv := ⟨fun i => r.refl i.val, r.symm, r.trans⟩

def tagBlock (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c)) (i : α) :
    Σ c : Quotient s, Quotient (f c) :=
  ⟨Quotient.mk s i, Quotient.mk _ ⟨i, rfl⟩⟩

def assembleRefinement (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c)) : Setoid α :=
  Setoid.ker (tagBlock s f)

omit [Fintype α] in
private theorem tagBlock_on_block (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c))
    (c : Quotient s) (x : Block s c) :
    tagBlock s f x.val = ⟨c, Quotient.mk (f c) x⟩ := by
  rcases x with ⟨i, hi⟩
  subst c
  rfl

omit [Fintype α] in
private theorem assembleRefinement_refines (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c)) :
    Refines (assembleRefinement s f) s :=
  fun _ _ h => Quotient.exact (congrArg Sigma.fst h)

omit [Fintype α] in
private theorem onBlock_assemble (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c))
    (c : Quotient s) :
    onBlock (assembleRefinement s f) s c = f c := by
  apply Setoid.ext
  intro x y
  change tagBlock s f x.val = tagBlock s f y.val ↔ (f c).r x y
  rw [tagBlock_on_block, tagBlock_on_block, Sigma.mk.injEq]
  exact ⟨fun h => Quotient.exact (eq_of_heq h.2), fun h =>
    ⟨rfl, heq_of_eq (Quotient.sound h)⟩⟩

omit [Fintype α] in
private theorem assemble_onBlock (s r : Setoid α) (hr : Refines r s) :
    assembleRefinement s (onBlock r s) = r := by
  apply Setoid.ext
  intro i j
  change tagBlock s (onBlock r s) i = tagBlock s (onBlock r s) j ↔ _
  by_cases h : Quotient.mk s i = Quotient.mk s j
  · let c := Quotient.mk s i
    let x : Block s c := ⟨i, rfl⟩
    let y : Block s c := ⟨j, h.symm⟩
    change tagBlock s (onBlock r s) x.val = tagBlock s (onBlock r s) y.val ↔ _
    rw [tagBlock_on_block, tagBlock_on_block, Sigma.mk.injEq]
    exact ⟨fun h => (Quotient.exact (eq_of_heq h.2) : (onBlock r s c).r x y), fun h =>
      ⟨rfl, heq_of_eq (Quotient.sound (show (onBlock r s c).r x y from h))⟩⟩
  · exact iff_of_false (fun hx => h (congrArg Sigma.fst hx)) (fun hx =>
      h (Quotient.sound (hr i j hx)))

/-- A refinement of a fixed partition amounts to one partition of each block. -/
def refinementEquiv (s : Setoid α) :
    {r : Setoid α // Refines r s} ≃ ((c : Quotient s) → Setoid (Block s c)) where
  toFun r := onBlock r.1 s
  invFun f := ⟨assembleRefinement s f, assembleRefinement_refines s f⟩
  left_inv r := Subtype.ext (assemble_onBlock s r.1 r.2)
  right_inv f := funext (onBlock_assemble s f)

theorem card_assembleRefinement (s : Setoid α) (f : (c : Quotient s) → Setoid (Block s c)) :
    Fintype.card (Quotient (assembleRefinement s f)) =
      ∑ c, Fintype.card (Quotient (f c)) := by
  let g : Quotient (assembleRefinement s f) → Σ c : Quotient s, Quotient (f c) :=
    Quotient.lift (tagBlock s f) (fun _ _ h => h)
  have hi : Function.Injective g := by
    intro x y h
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
    exact Quotient.sound h
  have hs : Function.Surjective g := by
    rintro ⟨c,q⟩
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ i.val, tagBlock_on_block s f c i⟩
  rw [Fintype.card_congr (Equiv.ofBijective g ⟨hi, hs⟩), Fintype.card_sigma]




end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

def pullCoarsening (r : Setoid α) (t : Setoid (Quotient r)) : Setoid α where
  r i j := t.r (Quotient.mk r i) (Quotient.mk r j)
  iseqv := ⟨fun _ => t.refl _, t.symm, t.trans⟩

omit [Fintype α] in
private theorem refines_pull (r : Setoid α) (t : Setoid (Quotient r)) :
    Refines r (pullCoarsening r t) := by
  intro i j h
  change t.r (Quotient.mk r i) (Quotient.mk r j)
  rw [Quotient.sound h]

private def descendRelation (r s : Setoid α) (hr : Refines r s) :
    Quotient r → Quotient r → Prop :=
  fun x y => Quotient.liftOn₂ x y s.r (fun _ _ _ _ ha hb => propext
    ⟨fun h => s.trans (s.symm (hr _ _ ha)) (s.trans h (hr _ _ hb)),
     fun h => s.trans (hr _ _ ha) (s.trans h (s.symm (hr _ _ hb)))⟩)

private def descendCoarsening (r s : Setoid α) (hr : Refines r s) : Setoid (Quotient r) where
  r := descendRelation r s hr
  iseqv := by
    constructor
    · intro x
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
      exact s.refl _
    · intro x y h
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
      exact s.symm h
    · intro x y z h₁ h₂
      obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
      obtain ⟨k,rfl⟩ := Quotient.mk_surjective z
      exact s.trans h₁ h₂

def coarseningEquiv (r : Setoid α) :
    Setoid (Quotient r) ≃ {s : Setoid α // Refines r s} where
  toFun t := ⟨pullCoarsening r t, refines_pull r t⟩
  invFun s := descendCoarsening r s.1 s.2
  left_inv t := by
    apply Setoid.ext
    intro x y
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
    rfl
  right_inv s := Subtype.ext (Setoid.ext fun _ _ => Iff.rfl)

private def quotientPullEquiv (r : Setoid α) (t : Setoid (Quotient r)) :
    Quotient (pullCoarsening r t) ≃ Quotient t := by
  let g : Quotient (pullCoarsening r t) → Quotient t :=
    Quotient.lift (fun i => Quotient.mk t (Quotient.mk r i)) (fun _ _ h => Quotient.sound h)
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
    change Quotient.mk t (Quotient.mk r i) = Quotient.mk t (Quotient.mk r j) at h
    exact Quotient.sound (show t.r (Quotient.mk r i) (Quotient.mk r j) from Quotient.exact h)
  · intro z
    obtain ⟨q,rfl⟩ := Quotient.mk_surjective z
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ i, rfl⟩

private def fiberEquiv (r : Setoid α) (t : Setoid (Quotient r))
    (c : Quotient (pullCoarsening r t)) :
    Quotient (onBlock r (pullCoarsening r t) c) ≃ Block t (quotientPullEquiv r t c) := by
  let s := pullCoarsening r t
  let e := quotientPullEquiv r t
  let g : Quotient (onBlock r s c) → Block t (e c) :=
    Quotient.lift (fun x => ⟨Quotient.mk r x.val, by
      change e (Quotient.mk s x.val) = e c
      rw [x.2]⟩)
      (fun x y h => Subtype.ext (Quotient.sound (show r.r x.val y.val from h)))
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j,rfl⟩ := Quotient.mk_surjective y
    apply Quotient.sound
    have h' : Quotient.mk r i.val = Quotient.mk r j.val :=
      congrArg (fun z : Block t (e c) => z.val) h
    exact (show r.r i.val j.val from Quotient.exact h')
  · intro z
    obtain ⟨q,hq⟩ := z
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective q
    have hi : Quotient.mk s i = c := e.injective hq
    exact ⟨Quotient.mk _ ⟨i,hi⟩, Subtype.ext rfl⟩

/-- Total vertex weights of the coarse blocks. -/
def coarseParts (s : Setoid α) (w : α → ℕ) : Multiset ℕ :=
  Finset.univ.val.map (partitionWeights s w)

/-- Signed factorial weights from the number of fine blocks lying inside each
coarse block. -/
def refinementWeight (r s : Setoid α) : ℚ :=
  ∏ c : Quotient s, (-1 : ℚ) ^ (Fintype.card (Quotient (onBlock r s c)) - 1) *
    ((Fintype.card (Quotient (onBlock r s c)) - 1).factorial : ℚ)

private theorem coarseningWeight_pull (r : Setoid α) (t : Setoid (Quotient r)) :
    coarseningWeight r t = refinementWeight r (pullCoarsening r t) := by
  unfold coarseningWeight refinementWeight
  symm
  apply Fintype.prod_equiv (quotientPullEquiv r t)
  intro c
  rw [Fintype.card_congr (fiberEquiv r t c)]

private theorem coarseningParts_pull (r : Setoid α) (t : Setoid (Quotient r)) (w : α → ℕ) :
    coarseningParts r w t = coarseParts (pullCoarsening r t) w := by
  let s := pullCoarsening r t
  let e := quotientPullEquiv r t
  have hweight (c : Quotient s) :
      partitionWeights t (partitionWeights r w) (e c) = partitionWeights s w c := by
    unfold partitionWeights
    rw [Finset.sum_fiberwise_eq_sum_filter (g := Quotient.mk r)]
    apply Finset.sum_congr
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => e.injective (show e (Quotient.mk s x) = e c from h), fun h => congrArg e h⟩
    · intro i _
      rfl
  unfold coarseningParts coarseParts
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  apply congrArg (fun f : Quotient s → ℕ => Finset.univ.val.map f)
  exact funext hweight

/-- The same coefficient read from coarse partitions and their actual
allowed refinements. -/
theorem coarseningCoefficient_eq_refinementSum {n : ℕ} (w : α → ℕ)
    (P : Setoid α → Prop) (L : ℕ) (p : n.Partition) :
    coarseningCoefficient w P L p =
      ∑ s : Setoid α, if coarseParts s w = p.parts then
        ∑ r : {r : Setoid α // Refines r s},
          if P r.1 ∧ Fintype.card (Quotient r.1) ≤ L then
            refinementWeight r.1 s else 0
        else 0 := by
  let term (r s : Setoid α) : ℚ :=
    if P r ∧ Fintype.card (Quotient r) ≤ L then
      if coarseParts s w = p.parts then refinementWeight r s else 0
    else 0
  have h₁ : coarseningCoefficient w P L p =
      ∑ r : Setoid α, ∑ s : {s : Setoid α // Refines r s}, term r s.1 := by
    unfold coarseningCoefficient
    apply Finset.sum_congr rfl
    intro r _
    by_cases hr : P r ∧ Fintype.card (Quotient r) ≤ L
    · simp only [term, ite_eq_left hr]
      apply Fintype.sum_equiv (coarseningEquiv r)
      intro t
      change (if coarseningParts r w t = p.parts then coarseningWeight r t else 0) =
        (if coarseParts (pullCoarsening r t) w = p.parts then
          refinementWeight r (pullCoarsening r t) else 0)
      rw [coarseningParts_pull, coarseningWeight_pull]
    · simp [term, hr]
  rw [h₁]
  let swap : (Σ r : Setoid α, {s : Setoid α // Refines r s}) ≃
      (Σ s : Setoid α, {r : Setoid α // Refines r s}) :=
    ⟨fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩, fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩,
      fun ⟨_,_,_⟩ => rfl, fun ⟨_,_,_⟩ => rfl⟩
  have hs : (∑ r : Setoid α, ∑ s : {s : Setoid α // Refines r s}, term r s.1) =
      ∑ s : Setoid α, ∑ r : {r : Setoid α // Refines r s}, term r.1 s := by
    rw [← Fintype.sum_sigma (fun x : Σ r : Setoid α, {s : Setoid α // Refines r s} =>
      term x.1 x.2.1), ← Fintype.sum_sigma (fun x : Σ s : Setoid α, {r : Setoid α // Refines r s} =>
      term x.2.1 x.1)]
    exact Fintype.sum_equiv swap _ _ (fun _ => rfl)
  rw [hs]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : coarseParts s w = p.parts <;> simp [term, hs]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
