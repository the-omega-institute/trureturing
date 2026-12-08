/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/FiberCongruence
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: The matching count modulo eight is twice a sum of squared grounded incidence minors. -/

import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GridEncoding
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GroundedGram
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.MatchingKernel
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GridExactness
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Fintype.Powerset
import Mathlib.FieldTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fibers of the Byun tail-assignment map

Fixing the labels assigned to bounded faces splits a tail assignment into
two supported bijections. Their domains retain the original black labels.
-/

namespace ByunAssignmentFibers

set_option autoImplicit false

open ByunGridEncoding

variable {p q : ℕ} {z : FaceCell p q}

/-- The bounded faces that survive deletion of the hole. -/
abbrev BoundedFacesExceptHole (z : FaceCell p q) := {w : FaceCell p q // w ≠ z}

/-- The labels assigned a tail in the right summand of `White`. -/
private def rightLabels (a : TailAssignment z) : Finset (Black p q) :=
  Finset.univ.filter fun b => (a.val b).isRight

@[simp] private theorem mem_rightLabels (a : TailAssignment z) (b : Black p q) :
    b ∈ rightLabels a ↔ (a.val b).isRight := by
  simp [rightLabels]

/-- The tail assignments whose bounded-face labels are exactly `S`. -/
private abbrev AssignmentFiber (z : FaceCell p q) (S : Finset (Black p q)) :=
  {a : TailAssignment z // rightLabels a = S}

/-- A bijection from the complementary labels to incident primal vertices. -/
abbrev PrimalSupported (S : Finset (Black p q)) :=
  {g : ↥(Sᶜ : Finset (Black p q)) ≃ Primal p q //
    ∀ b, (primalEnds b.val).1 = g b ∨ (primalEnds b.val).2 = g b}

/-- A bijection from the selected labels to incident surviving bounded faces. -/
abbrev DualSupported (z : FaceCell p q) (S : Finset (Black p q)) :=
  {g : ↥S ≃ BoundedFacesExceptHole z //
    ∀ b, (dualEnds b.val).1 = some (g b).val ∨ (dualEnds b.val).2 = some (g b).val}

variable {S : Finset (Black p q)}

private theorem mem_labels_iff_isRight (a : AssignmentFiber z S) (b : Black p q) :
    b ∈ S ↔ (a.val.val b).isRight := by
  have h := mem_rightLabels a.val b
  rw [a.property] at h
  exact h

private def primalSummand (a : AssignmentFiber z S) :
    ↥(Sᶜ : Finset (Black p q)) ≃ {w : White p q z // w.isLeft} :=
  a.val.val.subtypeEquiv fun b => by
    rw [Finset.mem_compl, mem_labels_iff_isRight a b]
    cases a.val.val b <;> simp [Sum.isLeft, Sum.isRight]

private def dualSummand (a : AssignmentFiber z S) :
    ↥S ≃ {w : White p q z // w.isRight} :=
  a.val.val.subtypeEquiv (mem_labels_iff_isRight a)

private def primalRestriction (a : AssignmentFiber z S) :
    ↥(Sᶜ : Finset (Black p q)) ≃ Primal p q :=
  (primalSummand a).trans Equiv.sumIsLeft

private def dualRestriction (a : AssignmentFiber z S) :
    ↥S ≃ BoundedFacesExceptHole z :=
  (dualSummand a).trans Equiv.sumIsRight

private theorem primalRestriction_spec (a : AssignmentFiber z S)
    (b : ↥(Sᶜ : Finset (Black p q))) :
    (Sum.inl (primalRestriction a b) : White p q z) = a.val.val b.val :=
  congrArg (fun w : {w : White p q z // w.isLeft} => w.val)
    (Equiv.sumIsLeft.symm_apply_apply (primalSummand a b))

private theorem dualRestriction_spec (a : AssignmentFiber z S) (b : ↥S) :
    (Sum.inr (dualRestriction a b) : White p q z) = a.val.val b.val :=
  congrArg (fun w : {w : White p q z // w.isRight} => w.val)
    (Equiv.sumIsRight.symm_apply_apply (dualSummand a b))

private def restrict (a : AssignmentFiber z S) : PrimalSupported S × DualSupported z S :=
  (⟨primalRestriction a, by
      intro b
      change TailIncident b.val (Sum.inl (primalRestriction a b) : White p q z)
      rw [primalRestriction_spec a b]
      exact a.val.property b.val⟩,
    ⟨dualRestriction a, by
      intro b
      change TailIncident b.val (Sum.inr (dualRestriction a b) : White p q z)
      rw [dualRestriction_spec a b]
      exact a.val.property b.val⟩)

private def complementLabels (S : Finset (Black p q)) :
    {b : Black p q // b ∉ S} ≃ ↥(Sᶜ : Finset (Black p q)) :=
  Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm

private def assembleEquiv (x : PrimalSupported S × DualSupported z S) :
    Black p q ≃ White p q z :=
  (Equiv.sumCompl (fun b : Black p q => b ∈ S)).symm.trans
    ((Equiv.sumCongr x.2.val ((complementLabels S).trans x.1.val)).trans (Equiv.sumComm _ _))

private theorem assembleEquiv_of_mem (x : PrimalSupported S × DualSupported z S)
    {b : Black p q} (hb : b ∈ S) :
    assembleEquiv x b = Sum.inr (x.2.val ⟨b, hb⟩) := by
  simp only [assembleEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hb]
  rfl

private theorem assembleEquiv_of_notMem (x : PrimalSupported S × DualSupported z S)
    {b : Black p q} (hb : b ∉ S) :
    assembleEquiv x b = Sum.inl (x.1.val ⟨b, Finset.mem_compl.mpr hb⟩) := by
  simp only [assembleEquiv, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hb]
  rfl

private def assemble (x : PrimalSupported S × DualSupported z S) : AssignmentFiber z S := by
  let a : TailAssignment z := ⟨assembleEquiv x, by
    intro b
    by_cases hb : b ∈ S
    · rw [assembleEquiv_of_mem x hb]
      exact x.2.property ⟨b, hb⟩
    · rw [assembleEquiv_of_notMem x hb]
      exact x.1.property ⟨b, Finset.mem_compl.mpr hb⟩⟩
  refine ⟨a, Finset.ext fun b => ?_⟩
  rw [mem_rightLabels]
  change (assembleEquiv x b).isRight ↔ b ∈ S
  by_cases hb : b ∈ S
  · simp [assembleEquiv_of_mem x hb, Sum.isRight, hb]
  · simp [assembleEquiv_of_notMem x hb, Sum.isRight, hb]

/-- The right-label fiber is the product of the two supported restrictions. -/
private def fiberEquiv (z : FaceCell p q) (S : Finset (Black p q)) :
    AssignmentFiber z S ≃ PrimalSupported S × DualSupported z S where
  toFun := restrict
  invFun := assemble
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro b
    change assembleEquiv (restrict a) b = a.val.val b
    by_cases hb : b ∈ S
    · rw [assembleEquiv_of_mem (restrict a) hb]
      exact dualRestriction_spec a ⟨b, hb⟩
    · rw [assembleEquiv_of_notMem (restrict a) hb]
      exact primalRestriction_spec a ⟨b, Finset.mem_compl.mpr hb⟩
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro b
      change primalRestriction (assemble x) b = x.1.val b
      exact Sum.inl.inj ((primalRestriction_spec (assemble x) b).trans
        (assembleEquiv_of_notMem x (Finset.mem_compl.mp b.property)))
    · apply Subtype.ext
      apply Equiv.ext
      intro b
      change dualRestriction (assemble x) b = x.2.val b
      exact Sum.inr.inj ((dualRestriction_spec (assemble x) b).trans
        (assembleEquiv_of_mem x b.property))

/-- An inhabited fiber uses one distinct label per surviving bounded face. -/
private theorem card_rightLabels_eq_faces (a : AssignmentFiber z S) :
    S.card = Fintype.card (BoundedFacesExceptHole z) := by
  rw [← Fintype.card_coe S]
  exact Fintype.card_congr ((fiberEquiv z S a).2.val)

end ByunAssignmentFibers

namespace ByunSignedMinor

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A signed incidence minor with grounded endpoints omitted from the columns. -/
private def signedMinor (R : Type*) [Ring R] (left right : ι → Option ι) : Matrix ι ι R :=
  Matrix.of fun i j => (if left i = some j then 1 else 0) - (if right i = some j then 1 else 0)

private theorem sum_endpoint {R : Type*} [Ring R] (v : ι → R) (endpoint : Option ι) :
    (∑ j, (if endpoint = some j then 1 else 0) * v j) = endpoint.elim 0 v := by
  cases endpoint with
  | none =>
    change (∑ j, (if none = some j then 1 else 0) * v j) = 0
    simp
  | some k =>
    change (∑ j, (if some k = some j then 1 else 0) * v j) = v k
    simp only [Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

private theorem signedMinor_mulVec_apply {R : Type*} [Ring R]
    (left right : ι → Option ι) (v : ι → R) (i : ι) :
    (signedMinor R left right *ᵥ v) i = (left i).elim 0 v - (right i).elim 0 v := by
  simp only [Matrix.mulVec_apply_eq_sum, signedMinor, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, sum_endpoint]

/-- A signed incidence minor singular over `ZMod 2` has zero integer determinant. -/
private theorem det_eq_zero_of_det_mod_two_eq_zero (left right : ι → Option ι)
    (hDet : ((Int.castRingHom (ZMod 2)).mapMatrix (signedMinor ℤ left right)).det = 0) :
    (signedMinor ℤ left right).det = 0 := by
  have hMap : (Int.castRingHom (ZMod 2)).mapMatrix (signedMinor ℤ left right) =
      signedMinor (ZMod 2) left right := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, signedMinor, Matrix.of_apply, map_sub,
      apply_ite (Int.castRingHom (ZMod 2)), map_one, map_zero]
  rw [hMap] at hDet
  obtain ⟨x, hx, hKernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  -- The canonical representative of a residue modulo two is either zero or one.
  let lift (a : ZMod 2) : ℤ := a.val
  let y (j : ι) : ℤ := lift (x j)
  have hy : y ≠ 0 := by
    intro hZero
    apply hx
    funext j
    have hj : ((x j).val : ℤ) = 0 := congrFun hZero j
    change x j = 0
    apply ZMod.val_injective 2
    rw [ZMod.val_zero]
    exact Nat.cast_eq_zero.mp hj
  have lift_endpoint (endpoint : Option ι) :
      lift (endpoint.elim 0 x) = endpoint.elim 0 y := by
    cases endpoint with
    | none =>
      change ((0 : ZMod 2).val : ℤ) = 0
      simp only [ZMod.val_zero, Nat.cast_zero]
    | some j => rfl
  have hKernelInt : signedMinor ℤ left right *ᵥ y = 0 := by
    funext i
    have hRow := congrFun hKernel i
    rw [signedMinor_mulVec_apply, Pi.zero_apply] at hRow
    -- Both grounded endpoints evaluate to zero, so the same equality covers empty rows.
    have hEndpoints := congrArg lift (sub_eq_zero.mp hRow)
    simp only [lift_endpoint] at hEndpoints
    rw [signedMinor_mulVec_apply, Pi.zero_apply]
    exact sub_eq_zero.mpr hEndpoints
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy, hKernelInt⟩

end ByunSignedMinor

/-!
# The Byun–Goddard fiber congruence

The matching count is the sum over square sets of black labels. An inhabited
fiber with positive dual nullity contributes a multiple of eight. At dual
nullity zero its cardinality is two and the signed minor has determinant square one.
-/

namespace ByunFiberCongruence

set_option autoImplicit false

open scoped BigOperators Matrix

/-- The only nonzero residue comes from dual nullity zero. -/
private theorem card_modEq_two_indicator (Fiber : Type*) (k d : ℕ)
    (hcard : Nonempty Fiber → Nat.card Fiber = 2 ^ k * 2 ^ d)
    (hzero : d = 0 → Nonempty Fiber ∧ k = 1)
    (hpos : 0 < d → Nonempty Fiber → k = d + 1) :
    Nat.card Fiber ≡ (if d = 0 then 2 else 0) [MOD 8] := by
  by_cases hd : d = 0
  · obtain ⟨hFiber, hk⟩ := hzero hd
    simp [hcard hFiber, hk, hd, Nat.ModEq]
  · rw [ite_eq_right hd]
    by_cases hFiber : Nonempty Fiber
    · rw [hcard hFiber, ← pow_add]
      have hk := hpos (Nat.pos_of_ne_zero hd) hFiber
      have hle : 3 ≤ k + d := by omega
      exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hle)
    · let : IsEmpty Fiber := ⟨fun a => hFiber ⟨a⟩⟩
      simpa only [Nat.card_of_isEmpty] using (Nat.ModEq.refl (n := 8) 0)

/-- Sum the residues over a finite partition with the exact determinant-square weights. -/
private theorem card_modEq_two_sum_det_sq {ι Total : Type*} [Fintype ι]
    (Fiber : ι → Type*) [∀ i, Finite (Fiber i)]
    (partition : (Σ i, Fiber i) ≃ Total)
    (k d : ι → ℕ) (det : ι → ℤ)
    (hcard : ∀ i, Nonempty (Fiber i) → Nat.card (Fiber i) = 2 ^ k i * 2 ^ d i)
    (hzero : ∀ i, d i = 0 → Nonempty (Fiber i) ∧ k i = 1)
    (hpos : ∀ i, 0 < d i → Nonempty (Fiber i) → k i = d i + 1)
    (hdet : ∀ i, det i ^ 2 = if d i = 0 then 1 else 0) :
    (Nat.card Total : ℤ) ≡ 2 * (∑ i, det i ^ 2) [ZMOD 8] := by
  have hterm (i : ι) : (Nat.card (Fiber i) : ℤ) ≡ 2 * det i ^ 2 [ZMOD 8] := by
    have hi := Int.natCast_modEq_iff.mpr
      (card_modEq_two_indicator (Fiber i) (k i) (d i) (hcard i) (hzero i) (hpos i))
    rw [hdet i]
    by_cases hd : d i = 0 <;> simpa [hd] using hi
  have hsum : (∑ i, (Nat.card (Fiber i) : ℤ)) ≡
      (∑ i, 2 * det i ^ 2) [ZMOD 8] :=
    Int.ModEq.sum fun i _ => hterm i
  rw [← Finset.mul_sum] at hsum
  rw [← Nat.card_congr partition, Nat.card_sigma, Nat.cast_sum]
  exact hsum

open ByunAssignmentFibers ByunGridEncoding

variable {p q : ℕ}

/-- The label sets indexing the square grounded incidence minors. -/
abbrev SquareLabels (z : FaceCell p q) :=
  {S : Finset (Black p q) // S.card = Fintype.card (BoundedFacesExceptHole z)}

private noncomputable def assignmentPartition (z : FaceCell p q) :
    (Σ S : SquareLabels z, AssignmentFiber z S.val) ≃ TailAssignment z :=
  Equiv.sigmaSubtypeFiberEquiv (rightLabels (z := z))
    (fun S => S.card = Fintype.card (BoundedFacesExceptHole z)) fun a =>
      card_rightLabels_eq_faces (show AssignmentFiber z (rightLabels a) from ⟨a, rfl⟩)

/-- Reindex a square grounded incidence minor by a common finite type. -/
def groundedMinor {z : FaceCell p q} (S : SquareLabels z)
    (rows : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ ↥S.val)
    (faces : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ BoundedFacesExceptHole z) :
    Matrix (Fin (Fintype.card (BoundedFacesExceptHole z)))
      (Fin (Fintype.card (BoundedFacesExceptHole z))) ℤ :=
  (ByunGroundedGram.groundedIncidence z).submatrix (fun i => (rows i).val) faces

noncomputable abbrev primalNullity {z : FaceCell p q} (S : SquareLabels z) :=
  Module.finrank (ZMod 2) (EvenEdgesOn S.valᶜ)

noncomputable abbrev dualNullity {z : FaceCell p q} (S : SquareLabels z) :=
  Module.finrank (ZMod 2) (HoleFacePotentialKernel S.val z)

private theorem card_binary (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

private theorem exists_supported_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hdet : A.det ≠ 0) :
    Nonempty {σ : Equiv.Perm ι // ∀ i, A i (σ i) ≠ 0} := by
  rw [← Matrix.det_transpose A, Matrix.det_apply'] at hdet
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨⟨σ, fun i hi => hσ ?_⟩⟩
  have hprod : (∏ j, Aᵀ (σ j) j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [hprod, mul_zero]

private theorem det_sq_eq_one_of_unique_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (σ : {σ : Equiv.Perm ι // ∀ i, A i (σ i) ≠ 0})
    (hunique : ∀ τ : {τ : Equiv.Perm ι // ∀ i, A i (τ i) ≠ 0}, τ = σ)
    (hentry : ∀ i, A i (σ.val i) ^ 2 = 1) :
    A.det ^ 2 = 1 := by
  classical
  have hdet : A.det = (Equiv.Perm.sign σ.val : ℤ) * ∏ i, A i (σ.val i) := by
    rw [← Matrix.det_transpose A, Matrix.det_apply']
    simp only [Matrix.transpose_apply, Int.cast_id]
    apply Finset.sum_eq_single σ.val
    · intro τ _ hτ
      have hmissing : ∃ i, A i (τ i) = 0 := by
        by_contra h
        have hs : ∀ i, A i (τ i) ≠ 0 := fun i hi => h ⟨i, hi⟩
        exact hτ (congrArg Subtype.val (hunique ⟨τ, hs⟩))
      obtain ⟨i, hi⟩ := hmissing
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    · simp
  have hsign : (Equiv.Perm.sign σ.val : ℤ) ^ 2 = 1 :=
    Int.isUnit_sq (Equiv.Perm.sign σ.val).isUnit
  have hprod : (∏ i, A i (σ.val i)) ^ 2 = 1 := by
    calc
      _ = ∏ i, A i (σ.val i) ^ 2 :=
        (Finset.prod_pow Finset.univ 2 (fun i => A i (σ.val i))).symm
      _ = ∏ _i : ι, (1 : ℤ) := Finset.prod_congr rfl fun i _ => hentry i
      _ = 1 := by simp
  rw [hdet, mul_pow, hsign, hprod, mul_one]

section GridMinors

variable {z : FaceCell p q} (S : SquareLabels z)
  (rows : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ ↥S.val)
  (faces : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ BoundedFacesExceptHole z)

private theorem minor_entry
    (i j : Fin (Fintype.card (BoundedFacesExceptHole z))) :
    ((groundedMinor S rows faces i j ≠ 0) ↔
      (dualEnds (rows i).val).1 = some (faces j).val ∨
      (dualEnds (rows i).val).2 = some (faces j).val) ∧
      (groundedMinor S rows faces i j ≠ 0 → groundedMinor S rows faces i j ^ 2 = 1) := by
  let b := (rows i).val
  let f := (faces j).val
  let entry : ℤ := (if (dualEnds b).1 = some f then 1 else 0) -
    (if (dualEnds b).2 = some f then 1 else 0)
  change (entry ≠ 0 ↔ (dualEnds b).1 = some f ∨ (dualEnds b).2 = some f) ∧
    (entry ≠ 0 → entry ^ 2 = 1)
  by_cases hl : (dualEnds b).1 = some f
  · have hr : (dualEnds b).2 ≠ some f :=
      fun h => dualEnds_ne z b (hl.trans h.symm)
    norm_num [entry, hl, hr]
  · by_cases hr : (dualEnds b).2 = some f <;>
      norm_num [entry, hl, hr]

private noncomputable def minorSupportEquiv :
    {σ : Equiv.Perm (Fin (Fintype.card (BoundedFacesExceptHole z))) //
      ∀ i, groundedMinor S rows faces i (σ i) ≠ 0} ≃ DualSupported z S.val :=
  (rows.equivCongr faces).subtypeEquiv fun σ => by
    constructor
    · intro h b
      simpa only [Equiv.equivCongr_apply_apply, Equiv.apply_symm_apply] using
        (minor_entry S rows faces (rows.symm b) (σ (rows.symm b))).1.mp (h (rows.symm b))
    · intro h i
      apply (minor_entry S rows faces i (σ i)).1.mpr
      simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using h (rows i)

end GridMinors

private def liveEndpoint (z : FaceCell p q) (a : Option (FaceCell p q)) :
    Option (BoundedFacesExceptHole z) :=
  a.bind fun f => if h : f ≠ z then some ⟨f, h⟩ else none

private theorem liveEndpoint_eq_some {z : FaceCell p q}
    (a : Option (FaceCell p q)) (f : BoundedFacesExceptHole z) :
    liveEndpoint z a = some f ↔ a = some f.val := by
  cases a with
  | none => simp [liveEndpoint]
  | some g =>
    by_cases hg : g = z
    · subst g
      simp [liveEndpoint, Ne.symm f.property]
    · simp [liveEndpoint, hg, Subtype.ext_iff]

private theorem endpointIndex_eq_some {z : FaceCell p q}
    (faces : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ BoundedFacesExceptHole z)
    (a : Option (FaceCell p q)) (j : Fin (Fintype.card (BoundedFacesExceptHole z))) :
    (liveEndpoint z a).map faces.symm = some j ↔ a = some (faces j).val := by
  rw [← liveEndpoint_eq_some a (faces j)]
  cases liveEndpoint z a <;> simp [Equiv.symm_apply_eq]

private theorem minor_det_eq_zero_of_binary_singular {z : FaceCell p q} (S : SquareLabels z)
    (rows : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ ↥S.val)
    (faces : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ BoundedFacesExceptHole z)
    (h : ((Int.castRingHom (ZMod 2)).mapMatrix (groundedMinor S rows faces)).det = 0) :
    (groundedMinor S rows faces).det = 0 := by
  let left i := (liveEndpoint z (dualEnds (rows i).val).1).map faces.symm
  let right i := (liveEndpoint z (dualEnds (rows i).val).2).map faces.symm
  have hminor : groundedMinor S rows faces = ByunSignedMinor.signedMinor ℤ left right := by
    apply Matrix.ext
    intro i j
    simp only [groundedMinor, Matrix.submatrix_apply, ByunGroundedGram.groundedIncidence,
      ByunSignedMinor.signedMinor, Matrix.of_apply, left, right, endpointIndex_eq_some faces]
  rw [hminor] at h ⊢
  exact ByunSignedMinor.det_eq_zero_of_det_mod_two_eq_zero left right h

private def alternateEndpoint {E X : Type*} [DecidableEq X]
    (ends : E → Option X × Option X) (ref : E ≃ X) (e : E) : Option X :=
  if (ends e).1 = some (ref e) then (ends e).2 else (ends e).1

private noncomputable def pairedSupportedEquivKer {E X : Type*}
    [Fintype E] [Fintype X] [DecidableEq X] (r : E → X → Prop)
    (ends : E → Option X × Option X)
    (hrepr : ∀ e x, r e x ↔ (ends e).1 = some x ∨ (ends e).2 = some x)
    (hDistinct : ∀ e x, ¬ ((ends e).1 = some x ∧ (ends e).2 = some x))
    (ref : {f : E ≃ X // ∀ e, r e (f e)}) :
    {f : E ≃ X // ∀ e, r e (f e)} ≃
      LinearMap.ker (ByunMatchingKernel.incidence ref.val (alternateEndpoint ends ref.val)) := by
  have hRef (e : E) := (hrepr e (ref.val e)).1 (ref.property e)
  have hOther (e : E) : alternateEndpoint ends ref.val e ≠ some (ref.val e) := by
    unfold alternateEndpoint
    split_ifs with hl
    · exact fun hr => hDistinct e (ref.val e) ⟨hl, hr⟩
    · exact hl
  refine ((Equiv.refl (E ≃ X)).subtypeEquiv ?_).trans
    (ByunMatchingKernel.supportedBijectionEquivKer ref.val (alternateEndpoint ends ref.val) hOther)
  intro f
  change (∀ e, r e (f e)) ↔
    ∀ e, f e = ref.val e ∨ alternateEndpoint ends ref.val e = some (f e)
  apply forall_congr'
  intro e
  rw [hrepr]
  by_cases hl : (ends e).1 = some (ref.val e)
  · rw [alternateEndpoint, ite_eq_left hl, hl, Option.some.injEq]
    exact or_congr eq_comm Iff.rfl
  · have hr := (hRef e).resolve_left hl
    rw [alternateEndpoint, ite_eq_right hl, hr, Option.some.injEq]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)

/-- The other primal endpoint, with the reference endpoint removed. -/
def primalAlternate {S : Finset (Black p q)}
    (ref : PrimalSupported S) : ↥(Sᶜ : Finset (Black p q)) → Option (Primal p q) :=
  alternateEndpoint (fun b => (some (primalEnds b.val).1, some (primalEnds b.val).2)) ref.val

/-- The other live dual endpoint, with the reference endpoint removed. -/
def dualAlternate {z : FaceCell p q} {S : Finset (Black p q)}
    (ref : DualSupported z S) : ↥S → Option (BoundedFacesExceptHole z) :=
  alternateEndpoint (fun b =>
    (liveEndpoint z (dualEnds b.val).1, liveEndpoint z (dualEnds b.val).2)) ref.val

private noncomputable def primalMatchingEquivKer {S : Finset (Black p q)}
    (ref : PrimalSupported S) :
    PrimalSupported S ≃
      LinearMap.ker (ByunMatchingKernel.incidence ref.val (primalAlternate ref)) := by
  refine pairedSupportedEquivKer
    (fun (b : ↥(Sᶜ : Finset (Black p q))) v =>
      (primalEnds b.val).1 = v ∨ (primalEnds b.val).2 = v)
    (fun b => (some (primalEnds b.val).1, some (primalEnds b.val).2)) ?_ ?_ ref
  · intro b v
    change ((primalEnds b.val).1 = v ∨ (primalEnds b.val).2 = v) ↔
      some (primalEnds b.val).1 = some v ∨ some (primalEnds b.val).2 = some v
    simp only [Option.some.injEq]
  · rintro b v ⟨hl, hr⟩
    exact primalEnds_ne b.val ((Option.some.inj hl).trans (Option.some.inj hr).symm)

private noncomputable def dualMatchingEquivKer {z : FaceCell p q} {S : Finset (Black p q)}
    (ref : DualSupported z S) :
    DualSupported z S ≃
      LinearMap.ker (ByunMatchingKernel.incidence ref.val (dualAlternate ref)) := by
  refine pairedSupportedEquivKer
    (fun (b : ↥S) (f : BoundedFacesExceptHole z) =>
      (dualEnds b.val).1 = some f.val ∨ (dualEnds b.val).2 = some f.val)
    (fun b => (liveEndpoint z (dualEnds b.val).1, liveEndpoint z (dualEnds b.val).2)) ?_ ?_ ref
  · intro b f
    change ((dualEnds b.val).1 = some f.val ∨ (dualEnds b.val).2 = some f.val) ↔
      liveEndpoint z (dualEnds b.val).1 = some f ∨ liveEndpoint z (dualEnds b.val).2 = some f
    simp only [liveEndpoint_eq_some]
  · rintro b f ⟨hl, hr⟩
    have hleft := (liveEndpoint_eq_some _ f).1 hl
    have hright := (liveEndpoint_eq_some _ f).1 hr
    exact dualEnds_ne z b.val (hleft.trans hright.symm)

/-- Square binary primal incidence, with rows indexed by an enumeration of the
complementary labels. -/
def primalMatrix {z : FaceCell p q} (S : SquareLabels z)
    (rows : Primal p q ≃ ↥(S.valᶜ : Finset (Black p q))) :
    Matrix (Primal p q) (Primal p q) (ZMod 2) :=
  Matrix.of fun i j =>
    (if (primalEnds (rows i).val).1 = j then 1 else 0) +
    (if (primalEnds (rows i).val).2 = j then 1 else 0)

private theorem primalMatrix_support {z : FaceCell p q} (S : SquareLabels z)
    (rows : Primal p q ≃ ↥(S.valᶜ : Finset (Black p q))) (i j : Primal p q) :
    primalMatrix S rows i j ≠ 0 ↔
      (primalEnds (rows i).val).1 = j ∨ (primalEnds (rows i).val).2 = j := by
  let b := (rows i).val
  change ((if (primalEnds b).1 = j then 1 else 0) +
      (if (primalEnds b).2 = j then 1 else 0) : ZMod 2) ≠ 0 ↔
    (primalEnds b).1 = j ∨ (primalEnds b).2 = j
  by_cases hl : (primalEnds b).1 = j
  · have hr : (primalEnds b).2 ≠ j := fun h => primalEnds_ne b (hl.trans h.symm)
    simp [hl, hr]
  · by_cases hr : (primalEnds b).2 = j <;> simp [hl, hr]

private theorem primal_nonempty_of_constant_kernel {z : FaceCell p q} (S : SquareLabels z)
    (rows : Primal p q ≃ ↥(S.valᶜ : Finset (Black p q)))
    (hconstant : ∀ x : Primal p q → ZMod 2, primalMatrix S rows *ᵥ x = 0 →
      ∀ i j, x i = x j) :
    Nonempty (PrimalSupported S.val) := by
  have hrow (i : Primal p q) : ∃ j, primalMatrix S rows i j ≠ 0 :=
    ⟨(primalEnds (rows i).val).1, (primalMatrix_support S rows i _).2 (Or.inl rfl)⟩
  have hones : primalMatrix S rows *ᵥ (1 : Primal p q → ZMod 2) = 0 := by
    have hsum (v : Primal p q) :
        (∑ j : Primal p q, if v = j then (1 : ZMod 2) else 0) = 1 := by
      simpa only [Finset.mem_univ, ite_true] using
        (Finset.sum_ite_eq Finset.univ v (fun _ => (1 : ZMod 2)))
    funext i
    simpa only [Matrix.mulVec_apply_eq_sum, primalMatrix, Matrix.of_apply, Pi.one_apply,
      Pi.zero_apply, mul_one, Finset.sum_add_distrib, hsum] using
      CharTwo.add_self_eq_zero (1 : ZMod 2)
  obtain ⟨σ, hσ⟩ := ByunPrimalMatchingExistence.exists_supported_equiv
    (primalMatrix S rows) hrow hones hconstant
  refine ⟨⟨rows.symm.trans σ, fun b => ?_⟩⟩
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
    (primalMatrix_support S rows (rows.symm b) (σ (rows.symm b))).1 (hσ (rows.symm b))

/-- An inhabited grid fiber has primal nullity one larger than its dual nullity. -/
private theorem primalNullity_eq_dualNullity_add_one {z : FaceCell p q} (S : SquareLabels z)
    (a : AssignmentFiber z S.val) : primalNullity S = dualNullity S + 1 := by
  let dual := (fiberEquiv z S.val a).2
  have hRoot := exists_facePotentialKernel_ne_zero_of_dual_tail_bijection
    S.val z dual.val dual.property
  exact (finrank_facePotentialKernel S.val).symm.trans
    (finrank_holeFacePotentialKernel_add_one_of_exists_ne_zero S.val z hRoot).symm

/-- Assemble the congruence for actual board matchings. Binary singularity
lifts to the integer minor, and nullity zero gives a unique dual assignment.
The kernel hypotheses identify the matching incidence maps with the restricted
grid maps and relate the square matrix kernels to the corresponding nullities. -/
theorem card_boardMatching_modEq_two_sum_det_sq (z : FaceCell p q)
    (rows : (S : SquareLabels z) →
      Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ ↥S.val)
    (faces : Fin (Fintype.card (BoundedFacesExceptHole z)) ≃ BoundedFacesExceptHole z)
    (primalRows : (S : SquareLabels z) → Primal p q ≃ ↥(S.valᶜ : Finset (Black p q)))
    (hPrimal : ∀ (S : SquareLabels z) (ref : PrimalSupported S.val),
      Nonempty (LinearMap.ker (ByunMatchingKernel.incidence ref.val (primalAlternate ref))
        ≃ EvenEdgesOn S.valᶜ))
    (hDual : ∀ (S : SquareLabels z) (ref : DualSupported z S.val),
      Nonempty (LinearMap.ker (ByunMatchingKernel.incidence ref.val (dualAlternate ref))
        ≃ HoleFacePotentialKernel S.val z))
    (hPrimalConstant : ∀ S : SquareLabels z, dualNullity S = 0 →
      ∀ x : Primal p q → ZMod 2, primalMatrix S (primalRows S) *ᵥ x = 0 →
        ∀ i j, x i = x j)
    (hDualDet : ∀ S : SquareLabels z, dualNullity S = 0 ↔
      ((Int.castRingHom (ZMod 2)).mapMatrix (groundedMinor S (rows S) faces)).det ≠ 0) :
    (Nat.card {M : (boardGraph z).Subgraph // M.IsPerfectMatching} : ℤ) ≡
      2 * (∑ S : SquareLabels z, (groundedMinor S (rows S) faces).det ^ 2) [ZMOD 8] := by
  have hExists (S : SquareLabels z) (hd : dualNullity S = 0) :
      Nonempty (AssignmentFiber z S.val) := by
    have hdet : (groundedMinor S (rows S) faces).det ≠ 0 := by
      intro h
      apply (hDualDet S).1 hd
      rw [← (Int.castRingHom (ZMod 2)).map_det (groundedMinor S (rows S) faces), h, map_zero]
    obtain ⟨σ⟩ := exists_supported_perm _ hdet
    obtain ⟨a⟩ := primal_nonempty_of_constant_kernel S (primalRows S) (hPrimalConstant S hd)
    exact ⟨(fiberEquiv z S.val).symm
      (a, minorSupportEquiv S (rows S) faces σ)⟩
  have hDet (S : SquareLabels z) :
      (groundedMinor S (rows S) faces).det ^ 2 = if dualNullity S = 0 then 1 else 0 := by
    by_cases hd : dualNullity S = 0
    · obtain ⟨a⟩ := hExists S hd
      let ref := (fiberEquiv z S.val a).2
      obtain ⟨kernel⟩ := hDual S ref
      let e := (dualMatchingEquivKer ref).trans kernel
      have hrank : Module.finrank (ZMod 2) (HoleFacePotentialKernel S.val z) = 0 := hd
      have hcard : Nat.card (DualSupported z S.val) = 1 := by
        rw [Nat.card_congr e, card_binary, hrank, pow_zero]
      obtain ⟨dual, hUnique⟩ := Nat.card_eq_one_iff_exists.mp hcard
      let support := minorSupportEquiv S (rows S) faces
      let σ := support.symm dual
      rw [ite_eq_left hd]
      refine det_sq_eq_one_of_unique_support _ σ (fun τ => support.injective ?_) ?_
      · exact (hUnique (support τ)).trans (support.apply_symm_apply dual).symm
      · intro i
        exact (minor_entry S (rows S) faces i (σ.val i)).2 (σ.property i)
    · have hSingular :
          ((Int.castRingHom (ZMod 2)).mapMatrix (groundedMinor S (rows S) faces)).det = 0 := by
        by_contra h
        exact hd ((hDualDet S).2 h)
      simp [hd, minor_det_eq_zero_of_binary_singular S (rows S) faces hSingular]
  refine card_modEq_two_sum_det_sq
    (fun S : SquareLabels z => AssignmentFiber z S.val)
    ((assignmentPartition z).trans (boardMatchingEquiv z).symm)
    primalNullity dualNullity (fun S => (groundedMinor S (rows S) faces).det)
    ?_ ?_ ?_ hDet
  · rintro S ⟨a⟩
    let pair := fiberEquiv z S.val a
    obtain ⟨primalKernel⟩ := hPrimal S pair.1
    obtain ⟨dualKernel⟩ := hDual S pair.2
    let primal := (primalMatchingEquivKer pair.1).trans primalKernel
    let dual := (dualMatchingEquivKer pair.2).trans dualKernel
    rw [Nat.card_congr (fiberEquiv z S.val),
      Nat.card_prod, Nat.card_congr primal, Nat.card_congr dual,
      card_binary (EvenEdgesOn S.valᶜ), card_binary (HoleFacePotentialKernel S.val z)]
  · intro S hd
    obtain ⟨a⟩ := hExists S hd
    refine ⟨⟨a⟩, ?_⟩
    have hk := primalNullity_eq_dualNullity_add_one S a
    rwa [hd, zero_add] at hk
  · rintro S _ ⟨a⟩
    exact primalNullity_eq_dualNullity_add_one S a

end ByunFiberCongruence
