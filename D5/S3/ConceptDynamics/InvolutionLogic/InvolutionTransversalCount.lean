/- GID: D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An involution has no orbit transversal if it fixes a point; otherwise it has 2^(n/2) on n points and 2^|X| on an infinite type. -/

import D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversal
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Library-search audit trail (2026-12-05):
* Repository searches for `OrbitTransversal`, for `Function.Involutive` together with a
  cardinality, and for `2 ^ (Nat.card _ / 2)` found the defining module of orbit
  transversals. It characterizes a transversal by the preimage equation
  `involution ⁻¹' set = setᶜ`, shows that a transversal of any map forces that map to be
  fixed-point free, shows that an involution maps a transversal onto its complement, and
  relates singleton transversals to atomic negation. It records no count of transversals.
* Pinned Mathlib supplies parity facts only: `Equiv.Perm.card_fixedPoints_modEq` and
  `MonoidHom.FixedPointFree.odd_card_of_involutive`; no lemma counts the subsets meeting
  every orbit of an involution in exactly one point.
* The proof uses `Cardinal.mk_set`, `Cardinal.mk_sum_compl`, `Cardinal.mk_image_eq`,
  `Cardinal.add_eq_self`, and a well-order of the carrier to choose a reference
  transversal. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount

open D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversal
open Cardinal

universe u

/-- For an involution, a transversal contains a point exactly when it omits the partner. -/
private theorem mem_iff_partner_not_mem
    {X : Type u} {involution : X → X}
    (involutive : Function.Involutive involution) {set : Set X}
    (transversal : OrbitTransversal involution set) (x : X) :
    x ∈ set ↔ involution x ∉ set := by
  simpa only [involutive x] using transversal (involution x)

/-- A fixed-point-free involution has a transversal: keep the smaller end of every orbit
for a well-order of the carrier. -/
private theorem exists_orbitTransversal
    {X : Type u} {involution : X → X}
    (involutive : Function.Involutive involution)
    (fixedPointFree : ∀ x, involution x ≠ x) :
    ∃ reference : Set X, OrbitTransversal involution reference := by
  refine ⟨{x | WellOrderingRel x (involution x)}, fun x => ?_⟩
  change WellOrderingRel (involution x) (involution (involution x)) ↔
    ¬ WellOrderingRel x (involution x)
  rw [involutive x]
  constructor
  · intro below above
    exact asymm_of WellOrderingRel below above
  · intro notBelow
    rcases trichotomous_of WellOrderingRel x (involution x) with below | equal | above
    · exact absurd below notBelow
    · exact absurd equal.symm (fixedPointFree x)
    · exact above

/-- Relative to a reference transversal, a transversal keeps on every orbit either the
reference end or its partner, and the kept reference ends form an arbitrary subset. -/
private noncomputable def transversalsEquivSet
    {X : Type u} {involution : X → X}
    (involutive : Function.Involutive involution) (reference : Set X)
    (referenceTransversal : OrbitTransversal involution reference) :
    {set : Set X // OrbitTransversal involution set} ≃ Set reference where
  toFun set := {a | (a : X) ∈ set.1}
  invFun kept :=
    ⟨{x | (x ∈ reference ∧ x ∈ Subtype.val '' kept) ∨
        (x ∉ reference ∧ involution x ∉ Subtype.val '' kept)}, by
      generalize Subtype.val '' kept = keptEnds
      intro x
      have partner := referenceTransversal x
      have back := involutive x
      simp only [Set.mem_ofPred_eq, back]
      by_cases inReference : x ∈ reference <;> tauto⟩
  left_inv set := by
    apply Subtype.ext
    ext x
    have partner := referenceTransversal x
    have flips := mem_iff_partner_not_mem involutive set.2 x
    have keptIff (y : X) :
        y ∈ Subtype.val '' {a : reference | (a : X) ∈ set.1} ↔ y ∈ reference ∧ y ∈ set.1 := by
      constructor
      · rintro ⟨a, inSet, rfl⟩
        exact ⟨a.2, inSet⟩
      · rintro ⟨inReference, inSet⟩
        exact ⟨⟨y, inReference⟩, inSet, rfl⟩
    simp only [Set.mem_ofPred_eq, keptIff]
    by_cases inReference : x ∈ reference <;> tauto
  right_inv kept := by
    ext a
    simp only [Set.mem_ofPred_eq, Subtype.val_injective.mem_set_image, a.2,
      not_true_eq_false, false_and, or_false, true_and]

/-- A transversal and its complement are matched by the involution, so the carrier has
twice the cardinality of any transversal. -/
private theorem mk_eq_add_self
    {X : Type u} {involution : X → X}
    (involutive : Function.Involutive involution) {reference : Set X}
    (referenceTransversal : OrbitTransversal involution reference) :
    #X = #reference + #reference := by
  have same : #(involution '' reference) = #reference := mk_image_eq involutive.injective
  rw [image_eq_compl_of_orbitTransversal involutive referenceTransversal] at same
  rw [← mk_sum_compl reference, same]

/-- Without fixed points the transversals are as many as the subsets of one transversal,
and the carrier is twice that transversal. -/
private theorem mk_transversals_of_fixedPointFree
    {X : Type u} {involution : X → X}
    (involutive : Function.Involutive involution)
    (fixedPointFree : ∀ x, involution x ≠ x) :
    ∃ reference : Set X,
      #{set : Set X // OrbitTransversal involution set} = 2 ^ #reference ∧
        #X = #reference + #reference := by
  obtain ⟨reference, referenceTransversal⟩ :=
    exists_orbitTransversal involutive fixedPointFree
  refine ⟨reference, ?_, mk_eq_add_self involutive referenceTransversal⟩
  rw [mk_congr (transversalsEquivSet involutive reference referenceTransversal), mk_set]

/-- A fixed point leaves no transversal. -/
private theorem isEmpty_of_fixedPoint
    {X : Type u} {involution : X → X} (fixed : ∃ x, involution x = x) :
    IsEmpty {set : Set X // OrbitTransversal involution set} := by
  obtain ⟨x, fixedAt⟩ := fixed
  exact ⟨fun set => fixedPointFree_of_orbitTransversal set.2 x fixedAt⟩

open scoped Classical in
/-- An involution of a finite type has no orbit transversal when it fixes a point, and
otherwise exactly `2 ^ (n / 2)` of them, where `n` is the number of points. -/
theorem nat_card_orbitTransversal_eq
    {X : Type u} [Finite X] {involution : X → X}
    (involutive : Function.Involutive involution) :
    Nat.card {set : Set X // OrbitTransversal involution set} =
      if ∃ x, involution x = x then 0 else 2 ^ (Nat.card X / 2) := by
  split_ifs with fixed
  · have := isEmpty_of_fixedPoint fixed
    exact Nat.card_of_isEmpty
  · push Not at fixed
    obtain ⟨reference, count, halving⟩ :=
      mk_transversals_of_fixedPointFree involutive fixed
    have halvingNat : Nat.card X = Nat.card reference + Nat.card reference := by
      apply Nat.cast_injective (R := Cardinal.{u})
      rw [Nat.cast_add, Nat.cast_card, Nat.cast_card, halving]
    have half : (Nat.card reference + Nat.card reference) / 2 = Nat.card reference := by
      omega
    rw [halvingNat, half]
    apply Nat.cast_injective (R := Cardinal.{u})
    rw [Nat.cast_card, count, Nat.cast_pow, Nat.cast_ofNat, ← power_natCast, Nat.cast_card]

open scoped Classical in
/-- An involution of an infinite type has no orbit transversal when it fixes a point, and
otherwise as many as the type has subsets. -/
theorem mk_orbitTransversal_eq_of_infinite
    {X : Type u} [Infinite X] {involution : X → X}
    (involutive : Function.Involutive involution) :
    #{set : Set X // OrbitTransversal involution set} =
      if ∃ x, involution x = x then 0 else 2 ^ #X := by
  split_ifs with fixed
  · have := isEmpty_of_fixedPoint fixed
    exact mk_eq_zero _
  · push Not at fixed
    obtain ⟨reference, count, halving⟩ :=
      mk_transversals_of_fixedPointFree involutive fixed
    have infiniteReference : ℵ₀ ≤ #reference := by
      by_contra small
      push Not at small
      have finiteCarrier : #X < ℵ₀ := halving ▸ add_lt_aleph0 small small
      exact (not_lt_of_ge (infinite_iff.mp ‹Infinite X›)) finiteCarrier
    rw [count, halving, add_eq_self infiniteReference]

/-- The swap of the two Booleans has two transversals, `{true}` and `{false}`. -/
example : Nat.card {set : Set Bool // OrbitTransversal not set} = 2 := by
  rw [nat_card_orbitTransversal_eq Bool.involutive_not,
    ite_eq_right (by decide : ¬∃ b : Bool, (!b) = b)]
  simp

/-- The identity of the Booleans fixes a point and has no transversal. -/
example : Nat.card {set : Set Bool // OrbitTransversal id set} = 0 := by
  rw [nat_card_orbitTransversal_eq (fun _ => rfl), ite_eq_left ⟨true, rfl⟩]

/-- The antipodal map of the eight vertices of the three-cube has `2 ^ 4 = 16`
transversals. -/
example :
    Nat.card {set : Set (Fin 3 → Bool) // OrbitTransversal (fun x i => !x i) set} = 16 := by
  rw [nat_card_orbitTransversal_eq (fun x => funext fun i => Bool.not_not (x i)), ite_eq_right]
  · simp
  · rintro ⟨x, fixed⟩
    have atZero := congrFun fixed 0
    cases value : x 0 <;> simp [value] at atZero

/-- Involutivity is needed: the fixed-point-free four-cycle `x ↦ x + 1` on `Fin 4` has at
most two transversals, fewer than `2 ^ (4 / 2)`. -/
example :
    Nat.card {set : Set (Fin 4) // OrbitTransversal (fun x => x + 1) set} ≠
      2 ^ (Nat.card (Fin 4) / 2) := by
  classical
  have injective : Function.Injective
      (fun set : {set : Set (Fin 4) // OrbitTransversal (fun x => x + 1) set} =>
        decide ((0 : Fin 4) ∈ set.1)) := by
    rintro ⟨first, firstTransversal⟩ ⟨second, secondTransversal⟩ same
    simp only [decide_eq_decide] at same
    apply Subtype.ext
    have first0 := firstTransversal 0
    have first1 := firstTransversal 1
    have first2 := firstTransversal 2
    have second0 := secondTransversal 0
    have second1 := secondTransversal 1
    have second2 := secondTransversal 2
    ext x
    fin_cases x <;> simp_all
  have atMost := Nat.card_le_card_of_injective _ injective
  rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at atMost
  rw [Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin]
  omega

/-- Finiteness is needed in the natural-number form: flipping the Boolean coordinate of
`ℕ × Bool` has infinitely many transversals, so their `Nat.card` is `0`, not `2 ^ 0`. -/
example :
    Nat.card {set : Set (ℕ × Bool) // OrbitTransversal (fun p => (p.1, !p.2)) set} ≠
      2 ^ (Nat.card (ℕ × Bool) / 2) := by
  have involutive : Function.Involutive (fun p : ℕ × Bool => (p.1, !p.2)) := by
    intro p
    simp
  have noFixed : ¬∃ p : ℕ × Bool, (p.1, !p.2) = p := by
    rintro ⟨⟨n, b⟩, fixed⟩
    cases b <;> simp at fixed
  have count := mk_orbitTransversal_eq_of_infinite involutive
  rw [ite_eq_right noFixed] at count
  have infiniteTransversals :
      Infinite {set : Set (ℕ × Bool) // OrbitTransversal (fun p => (p.1, !p.2)) set} := by
    rw [infinite_iff, count]
    exact (infinite_iff.mp inferInstance).trans (cantor _).le
  rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]
  norm_num

/-- Involutivity is needed in the cardinal form: the fixed-point-free map `(n, k) ↦ (n, k + 1)`
on `ℕ × Fin 3` has no transversal, since the cycle through `(0, 0)` has odd length, while
`2 ^ #(ℕ × Fin 3)` is nonzero. -/
example :
    #{set : Set (ℕ × Fin 3) // OrbitTransversal (fun p => (p.1, p.2 + 1)) set} ≠
      2 ^ #(ℕ × Fin 3) := by
  have empty :
      IsEmpty {set : Set (ℕ × Fin 3) // OrbitTransversal (fun p => (p.1, p.2 + 1)) set} := by
    refine ⟨fun transversal => ?_⟩
    have atZero : ((0, 1) : ℕ × Fin 3) ∈ transversal.1 ↔ ((0, 0) : ℕ × Fin 3) ∉ transversal.1 :=
      transversal.2 (0, 0)
    have atOne : ((0, 2) : ℕ × Fin 3) ∈ transversal.1 ↔ ((0, 1) : ℕ × Fin 3) ∉ transversal.1 :=
      transversal.2 (0, 1)
    have atTwo : ((0, 0) : ℕ × Fin 3) ∈ transversal.1 ↔ ((0, 2) : ℕ × Fin 3) ∉ transversal.1 :=
      transversal.2 (0, 2)
    tauto
  rw [mk_eq_zero]
  exact (power_ne_zero _ two_ne_zero).symm

/-- Infiniteness is needed in the cardinal form: the swap of the two Booleans has two
transversals, while `2 ^ #Bool = 4`. -/
example : #{set : Set Bool // OrbitTransversal not set} ≠ 2 ^ #Bool := by
  have two : #{set : Set Bool // OrbitTransversal not set} = 2 := by
    rw [← Nat.cast_card, nat_card_orbitTransversal_eq Bool.involutive_not,
      ite_eq_right (by decide : ¬∃ b : Bool, (!b) = b)]
    simp
  rw [two, mk_bool]
  exact_mod_cast (by norm_num : (2 : ℕ) ≠ 2 ^ 2)

#print axioms nat_card_orbitTransversal_eq
#print axioms mk_orbitTransversal_eq_of_infinite

end D5.S3.ConceptDynamics.InvolutionLogic.InvolutionTransversalCount
