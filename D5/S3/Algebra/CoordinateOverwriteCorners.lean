/- GID: D5/S3/Algebra/CoordinateOverwriteCorners
   generality: G
   mirror-B: D5/B/S3/Algebra/CoordinateOverwriteCorners
   mirror-E: none(waiver:parameterized-coordinate-overwrite)
   anchors: []
   utility: none
   digest: Four-output separation, recovery and exact pair counts for coordinate overwrites. -/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! Output rectangles for opposite compositions of coordinate overwrites. -/

set_option autoImplicit false

open Function Finset
open scoped BigOperators

namespace D5.S3.Algebra.CoordinateOverwriteCorners

variable {ι : Type*} {X : ι → Type*}

/-- A coordinate is kept at `none` and overwritten by the value at `some`. -/
abbrev Overwrite (X : ι → Type*) := (i : ι) → Option (X i)

/-- Evaluate a coordinate overwrite. -/
def eval (p : Overwrite X) (d : (i : ι) → X i) (i : ι) : X i :=
  (p i).getD (d i)

/-- The corner indexed by composition order and input, in that order.
False first selects p after q, and false second selects d. -/
def corner (p q : Overwrite X) (d x : (i : ι) → X i) (a : Bool × Bool) :
    (i : ι) → X i :=
  let input := if a.2 then x else d
  if a.1 then eval q (eval p input) else eval p (eval q input)

/-- Two local instructions write different values. -/
def conflict {α : Type*} (p q : Option α) : Prop :=
  match p, q with
  | some a, some b => a ≠ b
  | _, _ => False

/-- The input witness at a coordinate. -/
def inputWitness (p q : Overwrite X) (d x : (i : ι) → X i) (i : ι) : Prop :=
  p i = none ∧ q i = none ∧ d i ≠ x i

private theorem corner_coordinate_iff (p q : Overwrite X) (d x : (i : ι) → X i)
    (i : ι) (a b : Bool × Bool) :
    corner p q d x a i = corner p q d x b i ↔
      (a.1 = b.1 ∨ ¬ conflict (p i) (q i)) ∧
      (a.2 = b.2 ∨ ¬ inputWitness p q d x i) := by
  rcases a with ⟨s, t⟩
  rcases b with ⟨u, v⟩
  cases hp : p i <;> cases hq : q i <;>
    cases s <;> cases t <;> cases u <;> cases v <;>
    simp [corner, eval, conflict, inputWitness, hp, hq, eq_comm]

/-- Equality between corners requires agreement of their input and order
labels precisely in those directions that have a witness. -/
theorem corner_eq_iff (p q : Overwrite X) (d x : (i : ι) → X i) (a b : Bool × Bool) :
    corner p q d x a = corner p q d x b ↔
      (a.1 = b.1 ∨ ¬ ∃ i, conflict (p i) (q i)) ∧
      (a.2 = b.2 ∨ ¬ ∃ i, inputWitness p q d x i) := by
  rw [funext_iff]
  by_cases hs : a.1 = b.1 <;> by_cases ht : a.2 = b.2 <;>
    simp [corner_coordinate_iff, hs, ht, forall_and]

/-- Pairwise distinctness of the four corners is equivalent to the existence of
both types of coordinate witness. -/
theorem injective_corner_iff (p q : Overwrite X) (d x : (i : ι) → X i) :
    Injective (corner p q d x) ↔
      (∃ i, inputWitness p q d x i) ∧ (∃ i, conflict (p i) (q i)) := by
  classical
  constructor
  · intro h
    constructor
    · by_contra hi
      have he := h ((corner_eq_iff p q d x (false, false) (false, true)).mpr
        ⟨Or.inl rfl, Or.inr hi⟩)
      exact Bool.false_ne_true (congrArg Prod.snd he)
    · by_contra ho
      have he := h ((corner_eq_iff p q d x (false, false) (true, false)).mpr
        ⟨Or.inr ho, Or.inl rfl⟩)
      exact Bool.false_ne_true (congrArg Prod.fst he)
  · rintro ⟨hi, ho⟩ a b he
    have h := (corner_eq_iff p q d x a b).mp he
    exact Prod.ext (h.1.resolve_right (not_not_intro ho))
      (h.2.resolve_right (not_not_intro hi))

/-- Decode a missing value from the remaining three values at a coordinate. -/
def complete {α : Type*} [DecidableEq α] (a b c : α) : α :=
  if a = b then c else if a = c then b else a

/-- Recover any omitted corner from the other three, with no distinctness
requirement. The first supplied corner is diagonally opposite the omission. -/
theorem complete_corner [∀ i, DecidableEq (X i)] (p q : Overwrite X)
    (d x : (i : ι) → X i) (s t : Bool) (i : ι) :
    complete (corner p q d x (!s, !t) i) (corner p q d x (s, !t) i)
      (corner p q d x (!s, t) i) = corner p q d x (s, t) i := by
  cases hp : p i <;> cases hq : q i <;> cases s <;> cases t <;>
    simp [corner, eval, complete, hp, hq, eq_comm]

/-- On nontrivial coordinate alphabets, different instructions give different maps. -/
theorem eval_injective [∀ i, Nontrivial (X i)] :
    Injective (eval : Overwrite X → ((i : ι) → X i) → ((i : ι) → X i)) := by
  classical
  intro p q h
  let base : (i : ι) → X i := fun i => Classical.choice (inferInstance : Nonempty (X i))
  funext i
  have atValue (u : X i) : (p i).getD u = (q i).getD u := by
    simpa [eval] using congrFun (congrFun h (Function.update base i u)) i
  cases hp : p i <;> cases hq : q i
  · rfl
  · rename_i b
    obtain ⟨u, hu⟩ := exists_ne b
    exact (hu (by simpa [hp, hq] using atValue u)).elim
  · rename_i a
    obtain ⟨u, hu⟩ := exists_ne a
    exact (hu (by simpa [hp, hq] using (atValue u).symm)).elim
  · exact congrArg some (by simpa [hp, hq] using atValue (base i))

private def compatiblePairEquiv (α : Type*) :
    (Unit ⊕ α ⊕ α ⊕ α) ≃ {z : Option α × Option α // ¬ conflict z.1 z.2} where
  toFun
    | .inl _ => ⟨(none, none), by simp [conflict]⟩
    | .inr (.inl a) => ⟨(none, some a), by simp [conflict]⟩
    | .inr (.inr (.inl a)) => ⟨(some a, none), by simp [conflict]⟩
    | .inr (.inr (.inr a)) => ⟨(some a, some a), by simp [conflict]⟩
  invFun z :=
    match z.val with
    | (none, none) => .inl ()
    | (none, some a) => .inr (.inl a)
    | (some a, none) => .inr (.inr (.inl a))
    | (some a, some _) => .inr (.inr (.inr a))
  left_inv z := by rcases z with (⟨⟩ | (a | (a | a))) <;> rfl
  right_inv z := by
    rcases z with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · next a b =>
      have he : a = b := by simpa [conflict] using h
      subst b
      rfl

open scoped Classical in
private theorem card_compatiblePairs (α : Type*) [Fintype α] :
    ((univ : Finset (Option α × Option α)).filter (fun z : Option α × Option α => ¬ conflict z.1 z.2)).card =
      1 + 3 * Fintype.card α := by
  classical
  rw [← Fintype.card_subtype]
  have hc := Fintype.card_congr (compatiblePairEquiv α)
  simp only [Fintype.card_sum, Fintype.card_unit] at hc
  omega

private noncomputable def localPairs [∀ i, Fintype (X i)] (compatible : Bool) (i : ι) :
    Finset (Option (X i) × Option (X i)) := by
  classical
  exact if compatible then univ.filter (fun z => ¬ conflict z.1 z.2) else univ

private noncomputable def allowedPairs [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (d x : (i : ι) → X i)
    (compatible excludeInput : Bool) (i : ι) : Finset (Option (X i) × Option (X i)) :=
  if excludeInput ∧ d i ≠ x i then (localPairs (X := X) compatible i).erase (none, none)
    else localPairs (X := X) compatible i

private theorem card_localPairs [∀ i, Fintype (X i)] (c : Bool) (i : ι) :
    (localPairs (X := X) c i).card =
      if c then 1 + 3 * Fintype.card (X i) else (Fintype.card (X i) + 1)^2 := by
  classical
  cases c
  · simp [localPairs, Fintype.card_prod, Fintype.card_option, pow_two]
  · simpa [localPairs] using card_compatiblePairs (X i)

private theorem card_allowedPairs [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (d x : (i : ι) → X i)
    (c e : Bool) (i : ι) :
    (allowedPairs d x c e i).card = (if c then 1 + 3 * Fintype.card (X i)
      else (Fintype.card (X i) + 1)^2) - (if e ∧ d i ≠ x i then 1 else 0) := by
  classical
  have hm : (none, none) ∈ localPairs (X := X) c i := by
    cases c
    · simp [localPairs]
    · simp only [localPairs, ite_true, mem_filter]
      exact ⟨mem_univ _, by simp [conflict]⟩
  by_cases h : e ∧ d i ≠ x i
  · simp [allowedPairs, h, card_erase_of_mem hm, card_localPairs]
  · simp [allowedPairs, h, card_localPairs]

private theorem mem_allowedPairs [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (d x : (i : ι) → X i)
    (c e : Bool) (i : ι) (z : Option (X i) × Option (X i)) :
    z ∈ allowedPairs d x c e i ↔
      (c → ¬ conflict z.1 z.2) ∧ (e → ¬ (z.1 = none ∧ z.2 = none ∧ d i ≠ x i)) := by
  classical
  cases c <;> cases e <;> by_cases h : d i = x i <;>
    simp [allowedPairs, localPairs, h, Prod.ext_iff, and_comm]

private noncomputable def restrictedPairs [Fintype ι] [∀ i, Fintype (X i)]
    (d x : (i : ι) → X i) (c e : Bool) : Finset (Overwrite X × Overwrite X) := by
  classical
  exact univ.filter fun pq =>
    (c → ¬ ∃ i, conflict (pq.1 i) (pq.2 i)) ∧ (e → ¬ ∃ i, inputWitness pq.1 pq.2 d x i)

private theorem card_restrictedPairs [Fintype ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (d x : (i : ι) → X i) (c e : Bool) :
    (restrictedPairs d x c e).card = ∏ i, ((if c then 1 + 3 * Fintype.card (X i)
      else (Fintype.card (X i) + 1)^2) - (if e ∧ d i ≠ x i then 1 else 0)) := by
  classical
  calc
    _ = (Fintype.piFinset (allowedPairs d x c e)).card := by
      apply card_bijective (fun pq i => (pq.1 i, pq.2 i))
      · exact ⟨fun p q h => Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
          (funext fun i => congrArg Prod.snd (congrFun h i)),
          fun z => ⟨(fun i => (z i).1, fun i => (z i).2), funext fun _ => Prod.eta _⟩⟩
      · intro pq
        cases c <;> cases e <;>
          simp [restrictedPairs, Fintype.mem_piFinset, mem_allowedPairs, inputWitness,
            not_exists, forall_and]
    _ = _ := by simp only [Fintype.card_piFinset, card_allowedPairs]

/-- Ordered pairs whose two opposite compositions on the two inputs have
four distinct values. -/
noncomputable def separatingPairs [Fintype ι] [∀ i, Fintype (X i)]
    (d x : (i : ι) → X i) : Finset (Overwrite X × Overwrite X) := by
  classical
  exact univ.filter fun pq => Injective (corner pq.1 pq.2 d x)

/-- Exact count for finite, possibly unequal coordinate alphabets. The second
subtraction removes the no-conflict pairs that have an input witness. -/
theorem card_separatingPairs [Fintype ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (d x : (i : ι) → X i) :
    (separatingPairs d x).card =
      (∏ i, (Fintype.card (X i) + 1)^2) -
        (∏ i, ((Fintype.card (X i) + 1)^2 - (if d i ≠ x i then 1 else 0))) -
        ((∏ i, (1 + 3 * Fintype.card (X i))) -
          (∏ i, (1 + 3 * Fintype.card (X i) - (if d i ≠ x i then 1 else 0)))) := by
  classical
  let noInput := restrictedPairs d x false true
  let noOrder := restrictedPairs d x true false
  let neither := restrictedPairs d x true true
  have he : separatingPairs d x = univ \ (noInput ∪ noOrder) := by
    ext pq
    simp [separatingPairs, noInput, noOrder, restrictedPairs, injective_corner_iff]
  have hm : noInput ∩ noOrder = neither := by
    ext pq
    simp [noInput, noOrder, neither, restrictedPairs, and_comm]
  have hsub : neither ⊆ noOrder := by rw [← hm]; exact inter_subset_right
  have hcard := card_union_add_card_inter noInput noOrder
  rw [hm] at hcard
  have hle := card_le_card hsub
  have ht := card_restrictedPairs d x false false
  simp only [restrictedPairs, Bool.false_eq_true, false_implies, and_self, filter_true,
    card_univ, ite_false, false_and, Nat.sub_zero] at ht
  have hI := card_restrictedPairs d x false true
  have hO := card_restrictedPairs d x true false
  have hN := card_restrictedPairs d x true true
  simp only [Bool.false_eq_true, false_and, true_and, ite_false, ite_true,
    Nat.sub_zero] at hI hO hN
  change noInput.card = _ at hI
  change noOrder.card = _ at hO
  change neither.card = _ at hN
  rw [he, card_sdiff_of_subset (subset_univ _), card_univ]
  omega

end D5.S3.Algebra.CoordinateOverwriteCorners
