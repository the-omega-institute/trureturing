/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Idempotent corners preserve the cocycle lifts over commutative algebras. -/

import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Whiskering
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRealization
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedRationalDescent
import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints
import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphAutomorphismFunctor

/-!
# Cocycle lifts on permutation corners

Each nonzero permutation corner has a unique quotient label and retains its
own scalar root of unity, even when the scalar polynomial does not split.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints

open scoped BigOperators
open Function DiagonalRingMonomial WeightedPairedCocycleRealization
open WeightedPairedDigraphEvolutionAlgebra WeightedPairedRationalDescent
open WeightedPairedDigraphRingPoints (mapParameters monomial automorphismMatrix)
open WeightedPairedConstantPoints (Partition)
open PairedDigraphEvolutionAlgebra (Coordinates GraphAut pairedPerm)
open PairedDigraphRingPoints (Aut rowPerm)
open D5.S3.FiniteGroups.CayleyDigraph.Subdivision

variable {K S Q : Type*} [Field K] [CommRing S] [Group Q]
variable {m : ℕ} {code : Option Q → ℕ} 

private abbrev Tagged (code : Option Q → ℕ) := Vertex code ⊕ Vertex code

/-- Row-to-column permutation of the monomial lift of a quotient element. -/
def row (hcode : Injective code) (q : Q) : Equiv.Perm (Tagged code) :=
  rowPerm adj (autEquiv hcode q)

private theorem row_injective (hcode : Injective code) : Injective (row hcode) := by
  intro q r he
  apply (autEquiv hcode).injective
  apply Subtype.ext
  apply Equiv.ext
  intro v
  exact Sum.inl.inj (congrArg (fun η : Equiv.Perm (Tagged code) => η.symm (.inl v)) he)

variable (c : Cocycle K Q m) (φ : K →+* S) (hm : 2 ≤ m) (hcode : Injective code)

local notation "root" => (Vertex.core (code := code) 1)
local notation "W" => (weight c (code := code))
local notation "A" => (Aut (product (fun v u => φ (W v u)) m))

private theorem connected (v : Vertex code) : Relation.EqvGen adj root v :=
  Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ (stronglyConnected root v).to_reflTransGen

private theorem support (v u : Vertex code) : W v u ≠ 0 ↔ adj v u :=
  ⟨fun h => by
    by_contra hn
    exact h ((unitWeights c v u).2 hn),
    fun h => ((unitWeights c v u).1 h).ne_zero⟩

private theorem normalized_eq (q : Q) (t : Parameters adj W m)
    (hroot : t.phase root = 1) (hperm : t.perm = autEquiv hcode q) :
    t = normalizedParameters c q := by
  let s := normalizedParameters c (code := code) q
  obtain ⟨z, hz, _⟩ := phase_fiber root connected (fun v u h => (unitWeights c v u).1 h) t s hperm
  have hz₁ : z = 1 := by
    have h := hz root
    rw [hroot, normalizedParameters_root, mul_one] at h
    exact h.symm
  have hphase : t.phase = s.phase := by
    funext v
    rw [hz, hz₁, one_mul]
  cases t with
  | mk p a hp =>
    change p = s.perm at hperm
    change a = s.phase at hphase
    subst p
    subst a
    rfl

variable [Fintype (Vertex code)] [DecidableEq (Vertex code)]

/-- Every nonzero permutation corner uses the prescribed lift of exactly one
quotient element, with its scalar fixed by the action at the root. -/
theorem corner_lift (a : A) (p : Equiv.Perm (Tagged code))
    (hp : permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p ≠ 0) :
    let P := (monomial hm a).partition
    let π := cornerProjection P p
    ∃! d : Q × rootsOfUnity (m - 1) (P.idem p).Corner,
      p = row hcode d.1 ∧
      ∀ x i, π (a.val x i) = d.2.val.val *
        π (actionLinear (mapParameters φ (normalizedParameters c d.1)) x i) := by
  obtain ⟨⟨t,z⟩, ht, huniq⟩ := normalized_corner φ hm adj_irrefl (support c) root connected a p hp
  obtain ⟨q,hq⟩ := (autEquiv hcode).surjective t.perm
  have he := normalized_eq c hcode q t ht.1 hq.symm
  subst t
  refine ⟨⟨q,z⟩, ⟨ht.2.1, ht.2.2⟩, ?_⟩
  intro ⟨r,u⟩ hu
  have hr : r = q := row_injective hcode (hu.1.symm.trans ht.2.1)
  subst r
  have hes := huniq ⟨normalizedParameters c q, u⟩
    ⟨normalizedParameters_root c q, hu.1, hu.2⟩
  have hscalar := congrArg (Prod.snd : Parameters adj W m × _ → _) hes
  exact Prod.ext rfl hscalar

/-- A partition is indexed by row permutations. Each nonzero piece records
the unique quotient label of that permutation and an arbitrary corner root. -/
structure CornerPoints (S : Type*) [CommRing S] (m : ℕ) (hcode : Injective code) where
  idempotent : Equiv.Perm (Tagged code) → S
  partition : CompleteOrthogonalIdempotents idempotent
  lift : ∀ p, idempotent p ≠ 0 →
    {q : Q // p = row hcode q} × rootsOfUnity (m - 1) (partition.idem p).Corner

set_option warn.classDefReducibility false in
private def assembly (b : CornerPoints S m hcode) :=
  assembleNormalizedPartition (E := adj) (w := W) φ hm root b.partition fun p hp =>
    ⟨⟨normalizedParameters c (b.lift p hp).1.val,
      normalizedParameters_root c _, (b.lift p hp).1.property⟩, (b.lift p hp).2⟩

/-- Assemble the actual automorphism from the quotient labels and scalar roots. -/
def assemble (b : CornerPoints S m hcode) : A :=
  (assembly c φ hm hcode b).default.val

private def recover (a : A) : CornerPoints S m hcode where
  idempotent := permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹)
  partition := (monomial hm a).partition
  lift p hp :=
    let d := (corner_lift c φ hm hcode a p hp).exists.choose
    ⟨⟨d.1, (corner_lift c φ hm hcode a p hp).exists.choose_spec.1⟩, d.2⟩

private theorem recover_spec (a : A) : assemble c φ hm hcode (recover c φ hm hcode a) = a := by
  let b := recover c φ hm hcode a
  let actual : {a' : A //
      permutationIdempotent (automorphismMatrix a') (automorphismMatrix a'⁻¹) = b.idempotent ∧
      ∀ p (hp : b.idempotent p ≠ 0) x i, cornerProjection b.partition p (a'.val x i) =
        (b.lift p hp).2.val.val *
          cornerProjection b.partition p
            (actionLinear (mapParameters φ (normalizedParameters c (b.lift p hp).1.val)) x i)} :=
    ⟨a, rfl, fun p hp => (corner_lift c φ hm hcode a p hp).exists.choose_spec.2⟩
  exact (congrArg Subtype.val ((assembly c φ hm hcode b).uniq actual)).symm

private theorem assemble_injective : Injective (assemble c φ hm hcode) := by
  rintro ⟨e, he, d⟩ ⟨f, hf, b⟩ hab
  have h := (assembly c φ hm hcode ⟨e, he, d⟩).default.property
  have h' := (assembly c φ hm hcode ⟨f, hf, b⟩).default.property
  have heq : e = f := by
    have hp := congrArg (fun a : A =>
      permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹)) hab
    exact h.1.symm.trans (hp.trans h'.1)
  subst f
  have hd : d = b := by
    funext p hp
    have hq : (d p hp).1 = (b p hp).1 :=
      Subtype.ext (row_injective hcode ((d p hp).1.property.symm.trans (b p hp).1.property))
    apply Prod.ext hq
    let s := normalizedParameters c (code := code) (d p hp).1.val
    let i : Tagged code := .inl root
    let j := pairedPerm s.perm.val i
    have hd' := h.2 p hp (fun _ => 1) j
    have hb' := h'.2 p hp (fun _ => 1) j
    change cornerProjection he p ((assemble c φ hm hcode ⟨e, he, d⟩).val _ _) = _ at hd'
    change cornerProjection he p ((assemble c φ hm hcode ⟨e, he, b⟩).val _ _) = _ at hb'
    rw [hab] at hd'
    have hs : actionLinear (mapParameters φ s) (fun _ => 1) j = 1 := by
      change actionLinear (mapParameters φ s) (fun _ => 1)
        (pairedPerm (mapParameters φ s).perm.val i) = 1
      rw [actionLinear_apply, WeightedPairedDigraphRingPoints.mapParameters_tagPhase]
      change φ (s.phase root).val.val * 1 = 1
      simp [s]
    apply rootsOfUnity.coe_injective
    have he' := hd'.symm.trans hb'
    change (d p hp).2.val.val * cornerProjection he p (actionLinear (mapParameters φ s) _ _) =
      (b p hp).2.val.val * cornerProjection he p
        (actionLinear (mapParameters φ (normalizedParameters c (b p hp).1.val)) _ _) at he'
    rw [← hq, hs, map_one, mul_one, mul_one] at he'
    exact he'
  cases hd
  rfl

/-- The corner data describe all actual automorphisms over any commutative
coefficient ring. In the zero ring every piece vanishes. -/
def cornerPointsEquiv : CornerPoints S m hcode ≃ A :=
  Equiv.ofBijective (assemble c φ hm hcode)
    ⟨assemble_injective c φ hm hcode,
      fun a => ⟨recover c φ hm hcode a, recover_spec c φ hm hcode a⟩⟩

section QuotientCoordinates

variable [Fintype Q]

/-- A quotient partition and a scalar root before the cocycle multiplication is imposed. -/
@[ext] structure PointData (Q S : Type*) [Fintype Q] [CommRing S] (m : ℕ) where
  quotient : Partition Q S
  scalar : rootsOfUnity (m - 1) S

private theorem sum_rows {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm (Tagged code) → M) (hf : ∀ p, (∀ q, row hcode q ≠ p) → f p = 0) :
    ∑ p, f p = ∑ q, f (row hcode q) := by
  classical
  let e : Q ↪ Equiv.Perm (Tagged code) := ⟨row hcode, row_injective hcode⟩
  change ∑ p, f p = ∑ q, f (e q)
  rw [← Finset.sum_map Finset.univ e f]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hp
  exact hf p fun q he => hp (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, he⟩)

private def inflated (a : Partition Q S) (p : Equiv.Perm (Tagged code)) : S := by
  classical
  exact if h : ∃ q, row hcode q = p then a.val h.choose else 0

private theorem inflated_row (a : Partition Q S) (q : Q) :
    inflated hcode a (row hcode q) = a.val q := by
  classical
  let h : ∃ r, row hcode r = row hcode q := ⟨q, rfl⟩
  unfold inflated
  rw [dite_eq_left h, row_injective hcode h.choose_spec]

private theorem inflated_zero (a : Partition Q S) (p : Equiv.Perm (Tagged code))
    (h : ∀ q, row hcode q ≠ p) : inflated hcode a p = 0 := by
  classical
  exact dite_eq_right (fun he => h he.choose he.choose_spec)

private theorem inflated_partition (a : Partition Q S) :
    CompleteOrthogonalIdempotents (inflated hcode a) := by
  classical
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · intro p r hpr
    by_cases hp : ∃ q, row hcode q = p
    · obtain ⟨q, rfl⟩ := hp
      by_cases hr : ∃ t, row hcode t = r
      · obtain ⟨t, rfl⟩ := hr
        rw [inflated_row, inflated_row]
        exact a.property.ortho (fun h => hpr (congrArg (row hcode) h))
      · rw [inflated_zero hcode a r (fun t ht => hr ⟨t, ht⟩), mul_zero]
    · rw [inflated_zero hcode a p (fun q hq => hp ⟨q, hq⟩), zero_mul]
  · rw [sum_rows hcode _ (inflated_zero hcode a)]
    simp only [inflated_row, a.property.complete]

private def toCorners (a : PointData Q S m) : CornerPoints S m hcode where
  idempotent := inflated hcode a.1
  partition := inflated_partition hcode a.1
  lift p hp := by
    have h : ∃ q, row hcode q = p := by
      by_contra hn
      exact hp (inflated_zero hcode a.1 p (fun q hq => hn ⟨q, hq⟩))
    exact ⟨⟨h.choose, h.choose_spec.symm⟩,
      restrictRootsOfUnity (cornerProjection (inflated_partition hcode a.1) p) (m - 1) a.2⟩

private def fromPartition (b : CornerPoints S m hcode) : Partition Q S where
  val q := b.idempotent (row hcode q)
  property := by
    refine ⟨⟨fun q => b.partition.idem _, fun q r h => b.partition.ortho ?_⟩, ?_⟩
    · exact fun he => h (row_injective hcode he)
    · rw [← sum_rows hcode]
      · exact b.partition.complete
      · intro p h
        by_contra hp
        exact h (b.lift p hp).1.val (b.lift p hp).1.property.symm

private def cornerScalar (b : CornerPoints S m hcode) (p : Equiv.Perm (Tagged code)) :
    rootsOfUnity (m - 1) (b.partition.idem p).Corner := by
  classical
  exact if hp : b.idempotent p ≠ 0 then (b.lift p hp).2 else 1

private def fromScalar (b : CornerPoints S m hcode) : rootsOfUnity (m - 1) S := by
  letI : NeZero (m - 1) := ⟨by omega⟩
  let E := b.partition.ringEquivOfComm
  let u := E.symm (fun p => (cornerScalar hcode b p).val.val)
  refine rootsOfUnity.mkOfPowEq u ?_
  apply E.injective
  rw [map_pow, map_one]
  funext p
  have he : E u p = (cornerScalar hcode b p).val.val :=
    congrFun (E.apply_symm_apply _) p
  change (E u p) ^ (m - 1) = 1
  rw [he]
  exact (mem_rootsOfUnity' _ _).mp (cornerScalar hcode b p).property

omit [Fintype Q] in
private theorem fromScalar_spec (b : CornerPoints S m hcode) (p : Equiv.Perm (Tagged code)) :
    cornerProjection b.partition p (fromScalar hm hcode b).val.val =
      (cornerScalar hcode b p).val.val :=
  congrFun (b.partition.ringEquivOfComm.apply_symm_apply _) p

private theorem fromScalar_toCorners (a : PointData Q S m) :
    fromScalar hm hcode (toCorners hcode a) = a.2 := by
  classical
  let b := toCorners hcode a
  apply rootsOfUnity.coe_injective
  apply b.partition.ringEquivOfComm.injective
  funext p
  change cornerProjection b.partition p (fromScalar hm hcode b).val.val =
    cornerProjection b.partition p a.2.val.val
  rw [fromScalar_spec]
  by_cases hp : b.idempotent p ≠ 0
  · rw [cornerScalar, dite_eq_left hp]
    rfl
  · apply Subtype.ext
    simp only [cornerScalar, dite_eq_right hp, Subgroup.coe_one, Units.val_one,
      cornerProjection_val]
    change b.idempotent p = b.idempotent p * a.2.val.val
    rw [not_ne_iff.mp hp, zero_mul]

private theorem toCorners_from (b : CornerPoints S m hcode) :
    toCorners hcode ⟨fromPartition hcode b, fromScalar hm hcode b⟩ = b := by
  classical
  let d := toCorners hcode ⟨fromPartition hcode b, fromScalar hm hcode b⟩
  have he : d.idempotent = b.idempotent := by
    funext p
    by_cases hp : ∃ q, row hcode q = p
    · obtain ⟨q, rfl⟩ := hp
      exact inflated_row hcode (fromPartition hcode b) q
    · rw [show d.idempotent p = inflated hcode (fromPartition hcode b) p from rfl,
        inflated_zero hcode _ _ (fun q hq => hp ⟨q, hq⟩)]
      by_contra hn
      have hb : b.idempotent p ≠ 0 := Ne.symm hn
      exact hp ⟨(b.lift p hb).1.val, (b.lift p hb).1.property.symm⟩
  have hs (p : Equiv.Perm (Tagged code)) (hp : d.idempotent p ≠ 0) :
      ((d.lift p hp).2.val.val).val =
        ((b.lift p (he ▸ hp)).2.val.val).val := by
    have hpb : b.idempotent p ≠ 0 := he ▸ hp
    change (cornerProjection d.partition p (fromScalar hm hcode b).val.val).val =
      ((b.lift p hpb).2.val.val).val
    rw [cornerProjection_val, he, ← cornerProjection_val b.partition,
      fromScalar_spec, cornerScalar, dite_eq_left hpb]
  suffices d = b from this
  clear_value d
  cases d with
  | mk e he' l =>
    cases b with
    | mk f hf l' =>
      change e = f at he
      subst f
      have hl : l = l' := by
        funext p hp
        apply Prod.ext
        · exact Subtype.ext
            (row_injective hcode ((l p hp).1.property.symm.trans (l' p hp).1.property))
        · exact rootsOfUnity.coe_injective (Subtype.ext (hs p hp))
      cases hl
      rfl

/-- The full automorphism set is parametrized by a quotient partition and one
global scalar root. The scalar is the tuple of its independent corner values. -/
def pointsEquiv : PointData Q S m ≃ A :=
  (Equiv.mk (toCorners hcode) (fun b => ⟨fromPartition hcode b, fromScalar hm hcode b⟩)
    (fun a => PointData.ext (Subtype.ext (funext (inflated_row hcode a.1)))
      (fromScalar_toCorners hm hcode a))
    (toCorners_from hm hcode)).trans (cornerPointsEquiv c φ hm hcode)

open scoped Classical in
private theorem corner_pick (a : PointData Q S m) (q r : Q) :
    let b := toCorners hcode a
    cornerProjection b.partition (row hcode q) (a.1.val r) = if r = q then 1 else 0 := by
  classical
  dsimp only
  apply Subtype.ext
  rw [cornerProjection_val]
  change inflated hcode a.1 (row hcode q) * a.1.val r = _
  rw [inflated_row]
  split
  · subst r
    exact (a.1.property.idem q).eq.trans (inflated_row hcode a.1 q).symm
  · exact a.1.property.ortho (Ne.symm ‹r ≠ q›)

/-- The assembled action is the scalar times the sum of normalized lifts
weighted by the quotient idempotents. -/
theorem points_apply (a : PointData Q S m) (x : Coordinates S (Vertex code)) (i : Tagged code) :
    (pointsEquiv c φ hm hcode a).val x i =
      a.2.val.val * ∑ q, a.1.val q *
        actionLinear (mapParameters φ (normalizedParameters c q)) x i := by
  classical
  let b := toCorners hcode a
  apply b.partition.ringEquivOfComm.injective
  funext p
  let π := cornerProjection b.partition p
  change π ((assemble c φ hm hcode b).val x i) =
    π (a.2.val.val * ∑ q, a.1.val q * actionLinear
      (mapParameters φ (normalizedParameters c q)) x i)
  by_cases hp : b.idempotent p ≠ 0
  · obtain ⟨q, hq⟩ := (b.lift p hp).1
    have hb := (assembly c φ hm hcode b).default.property.2 p hp x i
    change π ((assemble c φ hm hcode b).val x i) =
      π a.2.val.val * π (actionLinear (mapParameters φ (normalizedParameters c
        (b.lift p hp).1.val)) x i) at hb
    have hq' : (b.lift p hp).1.val = q :=
      row_injective hcode ((b.lift p hp).1.property.symm.trans hq)
    rw [hb, map_mul, map_sum, hq']
    congr 1
    rw [Finset.sum_eq_single q]
    · rw [map_mul]
      have he : π (a.1.val q) = 1 := by
        dsimp only [π]
        rw [hq, corner_pick hcode a, ite_eq_left rfl]
      rw [he, one_mul]
    · intro r _ hr
      rw [map_mul]
      have he : π (a.1.val r) = 0 := by
        dsimp only [π]
        rw [hq, corner_pick hcode a, ite_eq_right hr]
      rw [he, zero_mul]
    · simp
  · apply Subtype.ext
    simp only [π, cornerProjection_val, not_ne_iff.mp hp, zero_mul]

/-- Base change maps the quotient idempotents and the scalar root separately. -/
def mapPointData {T : Type*} [CommRing T] (f : S →+* T)
    (a : PointData Q S m) : PointData Q T m :=
  ⟨WeightedPairedConstantPoints.mapPartition f a.1, restrictRootsOfUnity f (m - 1) a.2⟩

/-- Every coefficient map commutes with the assembled automorphism on coordinates. -/
theorem points_natural {T : Type*} [CommRing T] (f : S →+* T)
    (a : PointData Q S m) (x : Coordinates S (Vertex code)) (i : Tagged code) :
    f ((pointsEquiv c φ hm hcode a).val x i) =
      (pointsEquiv c (f.comp φ) hm hcode (mapPointData f a)).val (f ∘ x) i := by
  rw [points_apply, points_apply, map_mul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [map_mul, WeightedPairedDigraphRingPoints.actionLinear_map]
  rfl

omit [Group Q] in
private theorem refinement (a b : Partition Q S) :
    CompleteOrthogonalIdempotents (fun p : Q × Q => a.val p.1 * b.val p.2) := by
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · rintro ⟨q, r⟩ ⟨q', r'⟩ h
    change (a.val q * b.val r) * (a.val q' * b.val r') = 0
    rw [show (a.val q * b.val r) * (a.val q' * b.val r') =
      (a.val q * a.val q') * (b.val r * b.val r') by ac_rfl]
    by_cases hq : q = q'
    · rw [b.property.ortho (fun hr => h (Prod.ext hq hr)), mul_zero]
    · rw [a.property.ortho hq, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, b.property.complete, mul_one, a.property.complete]

private def multiplier (a b : Partition Q S) : rootsOfUnity (m - 1) S := by
  letI : NeZero (m - 1) := ⟨by omega⟩
  let E := (refinement a b).ringEquivOfComm
  let z (p : Q × Q) := restrictRootsOfUnity
    ((cornerProjection (refinement a b) p).comp φ) (m - 1) (c.value p.1 p.2)
  let u := E.symm (fun p => (z p).val.val)
  refine rootsOfUnity.mkOfPowEq u ?_
  apply E.injective
  rw [map_pow, map_one, E.apply_symm_apply]
  funext p
  exact (mem_rootsOfUnity' _ _).mp (z p).property

private theorem multiplier_mul_piece (a b : Partition Q S) (p : Q × Q) :
    (multiplier c φ hm a b).val.val * (a.val p.1 * b.val p.2) =
      (a.val p.1 * b.val p.2) * φ (c.value p.1 p.2).val.val := by
  let P := refinement a b
  let E := P.ringEquivOfComm
  have he := congrArg (fun y => (y p).val) (E.apply_symm_apply
    (fun r => cornerProjection P r (φ (c.value r.1 r.2).val.val)))
  change (cornerProjection P p (multiplier c φ hm a b).val.val).val =
    (cornerProjection P p (φ (c.value p.1 p.2).val.val)).val at he
  rw [cornerProjection_val, cornerProjection_val] at he
  rw [mul_comm ((multiplier c φ hm a b).val.val)]
  exact he

/-- The quotient multiplies by convolution and each common corner contributes
one cocycle value to the scalar. -/
def twistedMul (a b : PointData Q S m) : PointData Q S m :=
  ⟨WeightedPairedConstantPoints.convolution a.1 b.1,
    a.2 * b.2 * multiplier c φ hm a.1 b.1⟩

omit [Fintype (Vertex code)] [DecidableEq (Vertex code)] [Fintype Q] in
private theorem scaled_lift (a : Extension c φ)
    (x : Coordinates S (Vertex code)) (i : Tagged code) :
    actionLinear (pointParameters c φ a) x i =
      a.scalar.val.val * actionLinear (mapParameters φ (normalizedParameters c a.quotient)) x i := by
  let t := pointParameters c φ (code := code) a
  obtain ⟨j, rfl⟩ := (pairedPerm t.perm.val).surjective i
  change actionLinear t x (pairedPerm t.perm.val j) =
    _ * actionLinear (mapParameters φ (normalizedParameters c a.quotient)) x
      (pairedPerm (mapParameters φ (normalizedParameters c a.quotient)).perm.val j)
  rw [actionLinear_apply, actionLinear_apply]
  cases j <;> exact mul_assoc _ _ _

omit [DecidableEq (Vertex code)] [Fintype Q] in
include hm hcode in
private theorem normalized_comp (q r : Q) (x : Coordinates S (Vertex code)) (i : Tagged code) :
    actionLinear (mapParameters φ (normalizedParameters c q))
        (actionLinear (mapParameters φ (normalizedParameters c r)) x) i =
      φ (c.value q r).val.val * actionLinear (mapParameters φ (normalizedParameters c (q * r))) x i := by
  let G := (groupAction c φ hcode).actionHom (by omega : 0 < m)
  let a : Extension c φ := ⟨1, q⟩
  let b : Extension c φ := ⟨1, r⟩
  have he := congrArg (fun (g : A) => g.val x i) (G.map_mul a b)
  change actionLinear (pointParameters c φ (a * b)) x i =
    actionLinear (pointParameters c φ a) (actionLinear (pointParameters c φ b) x) i at he
  rw [scaled_lift, scaled_lift, show actionLinear (pointParameters c φ b) x =
      actionLinear (mapParameters φ (normalizedParameters c r)) x by
      funext j
      simpa only [b, Subgroup.coe_one, Units.val_one, one_mul] using scaled_lift c φ b x j] at he
  change (1 * 1 * φ (c.value q r).val.val) *
      actionLinear (mapParameters φ (normalizedParameters c (q * r))) x i =
    1 * actionLinear (mapParameters φ (normalizedParameters c q))
      (actionLinear (mapParameters φ (normalizedParameters c r)) x) i at he
  simpa only [one_mul] using he.symm

open scoped Classical in
private theorem convolution_sum (a b : Partition Q S) (f : Q → S) :
    ∑ k, (WeightedPairedConstantPoints.convolution a b).val k * f k =
      ∑ p : Q × Q, (a.val p.1 * b.val p.2) * f (p.1 * p.2) := by
  change (∑ k, (∑ p : Q × Q, if p.1 * p.2 = k then a.val p.1 * b.val p.2 else 0) *
      f k) = _
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp [eq_comm]

private theorem pointsEquiv_mul (a b : PointData Q S m) :
    pointsEquiv c φ hm hcode (twistedMul c φ hm a b) =
      pointsEquiv c φ hm hcode a * pointsEquiv c φ hm hcode b := by
  classical
  let L (q : Q) := actionLinear (mapParameters φ (normalizedParameters c (code := code) q))
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  change (pointsEquiv c φ hm hcode (twistedMul c φ hm a b)).val x i =
    (pointsEquiv c φ hm hcode a).val ((pointsEquiv c φ hm hcode b).val x) i
  rw [points_apply, points_apply]
  have hb : (pointsEquiv c φ hm hcode b).val x =
      b.2.val.val • ∑ r, b.1.val r • L r x := by
    funext j
    rw [points_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, L]
  rw [hb]
  change (a.2.val.val * b.2.val.val * (multiplier c φ hm a.1 b.1).val.val) *
      (∑ k, (WeightedPairedConstantPoints.convolution a.1 b.1).val k * L k x i) =
    a.2.val.val * ∑ q, a.1.val q * (L q) (b.2.val.val • ∑ r, b.1.val r • L r x) i
  rw [convolution_sum]
  simp only [map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp only [Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  have hcomp := normalized_comp c φ hm hcode q r x i
  change L q (L r x) i = _ at hcomp
  rw [hcomp]
  have hpiece := multiplier_mul_piece c φ hm a.1 b.1 (q, r)
  dsimp only at hpiece
  calc
    _ = a.2.val.val * b.2.val.val *
        ((multiplier c φ hm a.1 b.1).val.val * (a.1.val q * b.1.val r)) *
        L (q * r) x i := by ac_rfl
    _ = _ := by rw [hpiece]; ac_rfl

/-- The group on the quotient partitions and scalar roots, with multiplication
given by the cocycle and convolution. -/
abbrev pointsGroup : Group (PointData Q S m) :=
  (pointsEquiv c φ hm hcode).group

/-- The explicit point group is the full automorphism group over the coefficient ring. -/
def pointsMulEquiv :
    letI := pointsGroup c φ hm hcode
    PointData Q S m ≃* A :=
  (pointsEquiv c φ hm hcode).mulEquiv

/-- The transported group multiplication is the explicit cocycle convolution. -/
theorem points_mul (a b : PointData Q S m) :
    letI := pointsGroup c φ hm hcode
    a * b = twistedMul c φ hm a b := by
  let _ := pointsGroup c φ hm hcode
  exact (pointsMulEquiv c φ hm hcode).injective
    ((pointsMulEquiv c φ hm hcode).map_mul a b |>.trans
      (pointsEquiv_mul c φ hm hcode a b).symm)

private theorem multiplier_sum (a b : Partition Q S) :
    (multiplier c φ hm a b).val.val =
      ∑ p : Q × Q, (a.val p.1 * b.val p.2) * φ (c.value p.1 p.2).val.val := by
  change (∑ p : Q × Q, (cornerProjection (refinement a b) p (φ (c.value p.1 p.2).val.val)).val) = _
  simp only [cornerProjection_val]

private theorem map_twistedMul {T : Type*} [CommRing T] (f : S →+* T) (a b : PointData Q S m) :
    mapPointData f (twistedMul c φ hm a b) =
      twistedMul c (f.comp φ) hm (mapPointData f a) (mapPointData f b) := by
  apply PointData.ext
  · exact (WeightedPairedConstantPoints.mapPartitionHom f).map_mul a.1 b.1
  · apply rootsOfUnity.coe_injective
    change f (a.2.val.val * b.2.val.val * (multiplier c φ hm a.1 b.1).val.val) =
      f a.2.val.val * f b.2.val.val *
        (multiplier c (f.comp φ) hm (mapPointData f a).1 (mapPointData f b).1).val.val
    rw [map_mul, map_mul, multiplier_sum, multiplier_sum, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    simp only [map_mul]
    rfl

/-- Coefficient transport is a homomorphism for the twisted multiplication. -/
def mapPointDataHom {T : Type*} [CommRing T] (f : S →+* T) :
    letI := pointsGroup c φ hm hcode
    letI := pointsGroup c (f.comp φ) hm hcode
    PointData Q S m →* PointData Q T m := by
  letI := pointsGroup c φ hm hcode
  letI := pointsGroup c (f.comp φ) hm hcode
  apply MonoidHom.mk' (mapPointData f)
  intro a b
  rw [points_mul c φ hm hcode, points_mul c (f.comp φ) hm hcode]
  exact map_twistedMul c φ hm f a b

/-- Base change of the actual automorphisms, defined on the two point coordinates. -/
def baseChange {T : Type*} [CommRing T] (f : S →+* T) :
    A →* Aut (product (fun v u => (f.comp φ) (W v u)) m) := by
  letI := pointsGroup c φ hm hcode
  letI := pointsGroup c (f.comp φ) hm hcode
  exact (pointsMulEquiv c (f.comp φ) hm hcode).toMonoidHom.comp
    ((mapPointDataHom c φ hm hcode f).comp (pointsMulEquiv c φ hm hcode).symm.toMonoidHom)

/-- The actual base-change map extends the coefficients of the automorphism. -/
theorem baseChange_apply {T : Type*} [CommRing T] (f : S →+* T)
    (a : A) (x : Coordinates S (Vertex code)) (i : Tagged code) :
    (baseChange c φ hm hcode f a).val (f ∘ x) i = f (a.val x i) := by
  let _ := pointsGroup c φ hm hcode
  obtain ⟨p, rfl⟩ := (pointsEquiv c φ hm hcode).surjective a
  have he : (pointsMulEquiv c φ hm hcode).symm (pointsEquiv c φ hm hcode p) = p :=
    (pointsMulEquiv c φ hm hcode).symm_apply_apply p
  change (pointsEquiv c (f.comp φ) hm hcode
    (mapPointData f ((pointsMulEquiv c φ hm hcode).symm (pointsEquiv c φ hm hcode p)))).val
      (f ∘ x) i = _
  rw [he, points_natural]

section Functors

open CategoryTheory

universe s

private theorem alg_comp {T : Type*} [CommRing T] [Algebra K S] [Algebra K T]
    (f : S →ₐ[K] T) : (f.toRingHom.comp (algebraMap K S)) = algebraMap K T :=
  RingHom.ext f.commutes

private def pointHomTo {T : Type*} [CommRing T] (f : S →+* T)
    (ψ : K →+* T) (hf : f.comp φ = ψ) :
    letI := pointsGroup c φ hm hcode
    letI := pointsGroup c ψ hm hcode
    PointData Q S m →* PointData Q T m := by
  subst ψ
  exact mapPointDataHom c φ hm hcode f

private theorem pointHomTo_apply {T : Type*} [CommRing T] (f : S →+* T)
    (ψ : K →+* T) (hf : f.comp φ = ψ) (a : PointData Q S m) :
    let _ := pointsGroup c φ hm hcode
    let _ := pointsGroup c ψ hm hcode
    pointHomTo c φ hm hcode f ψ hf a = mapPointData f a := by
  subst ψ
  rfl

/-- The cocycle group of points on commutative algebras over the base field. -/
def cocycleFunctor : CommAlgCat.{s} K ⥤ GrpCat.{max s _} where
  obj S :=
    letI := pointsGroup c (algebraMap K S) hm hcode
    GrpCat.of (PointData Q S m)
  map {S T} f := by
    letI := pointsGroup c (algebraMap K S) hm hcode
    letI := pointsGroup c (algebraMap K T) hm hcode
    exact GrpCat.ofHom (pointHomTo c (algebraMap K S) hm hcode f.hom.toRingHom
      (algebraMap K T) (alg_comp f.hom))
  map_id S := by
    apply ConcreteCategory.hom_ext
    intro a
    change pointHomTo c (algebraMap K S) hm hcode (𝟙 S : S ⟶ S).hom.toRingHom
      (algebraMap K S) (alg_comp (𝟙 S : S ⟶ S).hom) a = a
    rw [pointHomTo_apply]
    apply PointData.ext
    · apply Subtype.ext
      rfl
    · apply rootsOfUnity.coe_injective
      rfl
  map_comp {S T U} f g := by
    apply ConcreteCategory.hom_ext
    intro a
    change pointHomTo c (algebraMap K S) hm hcode (f ≫ g).hom.toRingHom
      (algebraMap K U) (alg_comp (f ≫ g).hom) a =
      pointHomTo c (algebraMap K T) hm hcode g.hom.toRingHom (algebraMap K U) (alg_comp g.hom)
        (pointHomTo c (algebraMap K S) hm hcode f.hom.toRingHom (algebraMap K T) (alg_comp f.hom) a)
    simp only [pointHomTo_apply]
    apply PointData.ext
    · apply Subtype.ext
      rfl
    · apply rootsOfUnity.coe_injective
      rfl

private def pointGroupIso (S : CommAlgCat.{s} K) :
    (cocycleFunctor c hm hcode).obj S ≅ GrpCat.of
      (Aut (product (fun v u => algebraMap K S (W v u)) m)) := by
  letI := pointsGroup c (algebraMap K S) hm hcode
  exact MulEquiv.toGrpIso (pointsMulEquiv c (algebraMap K S) hm hcode)

/-- The automorphism group functor of the weighted product with its
coefficient-extension maps. -/
def automorphismFunctor : CommAlgCat.{s} K ⥤ GrpCat.{max s _} where
  obj S := GrpCat.of (Aut (product (fun v u => algebraMap K S (W v u)) m))
  map {S T} f := (pointGroupIso c hm hcode S).inv ≫ (cocycleFunctor c hm hcode).map f ≫
    (pointGroupIso c hm hcode T).hom
  map_id S := by
    simp only [(cocycleFunctor c hm hcode).map_id]
    exact (pointGroupIso c hm hcode S).inv_hom_id
  map_comp f g := by
    simp only [(cocycleFunctor c hm hcode).map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- The cocycle point group is naturally isomorphic to the weighted algebra
automorphism group on all commutative algebras over the field. -/
def pointsIso : cocycleFunctor c hm hcode ≅ automorphismFunctor c hm hcode :=
  NatIso.ofComponents (pointGroupIso c hm hcode) (by
    intro S T f
    simp [automorphismFunctor])

end Functors

section Representation

open CategoryTheory
open scoped Polynomial TensorProduct
open PairedDigraphAutomorphismFunctor (rootPoints sumAlgHom)

variable (K Q)

/-- The coordinate algebra for the scalar kernel times the finite quotient
as an affine scheme. The cocycle changes its group law. -/
abbrev CoordinateRing (m : ℕ) :=
  AdjoinRoot (Polynomial.X ^ (m - 1) - 1 : K[X]) ⊗[K] (Q → K)

variable {K Q} [Algebra K S]

private def delta (q : Q) : Q → K := by
  classical
  exact Pi.single q 1

private def partitionEval : ((Q → K) →ₐ[K] S) ≃ Partition Q S := by
  classical
  refine ⟨fun f => ⟨fun q => f (delta q), ?_⟩, sumAlgHom, ?_, ?_⟩
  · exact (CompleteOrthogonalIdempotents.single (fun _ : Q => K)).map f.toRingHom
  · intro f
    apply AlgHom.ext
    intro x
    change (∑ i, algebraMap K S (x i) * f (delta i)) = f x
    have hx : (∑ i, algebraMap K (Q → K) (x i) * delta i) = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [delta]
      · intro i _ hij
        simp [delta, Pi.single_eq_of_ne hij.symm]
      · simp
    conv_rhs => rw [← hx, map_sum]
    simp only [map_mul, AlgHom.commutes]
  · intro p
    apply Subtype.ext
    funext q
    change (∑ j, algebraMap K S (Pi.single (M := fun _ : Q => K) q 1 j) * p.val j) = p.val q
    rw [Finset.sum_eq_single q]
    · simp
    · intro j _ hjq
      simp [Pi.single_eq_of_ne hjq]
    · simp

/-- The points of the tensor product carry exactly the partition and scalar coordinates. -/
def coordinateData : (CoordinateRing K Q m →ₐ[K] S) ≃ PointData Q S m := by
  letI : NeZero (m - 1) := ⟨by omega⟩
  refine ⟨fun f => ⟨partitionEval (f.comp Algebra.TensorProduct.includeRight),
    rootPoints (f.comp Algebra.TensorProduct.includeLeft)⟩,
    fun a => Algebra.TensorProduct.lift (rootPoints.symm a.2)
      (partitionEval.symm a.1) (fun _ _ => Commute.all _ _), ?_, ?_⟩
  · intro f
    apply Algebra.TensorProduct.ext
    · simp
    · simp only [Equiv.symm_apply_apply, Algebra.TensorProduct.lift_comp_includeRight]
      apply AlgHom.ext
      intro x
      rfl
  · intro a
    apply PointData.ext
    · simp
    · simp

omit [Group Q] in
private theorem coordinateData_natural {T : Type*} [CommRing T] [Algebra K T]
    (g : S →ₐ[K] T) (f : CoordinateRing K Q m →ₐ[K] S) :
    coordinateData hm (g.comp f) = mapPointData g.toRingHom (coordinateData hm f) := by
  apply PointData.ext
  · apply Subtype.ext
    rfl
  · apply rootsOfUnity.coe_injective
    rfl

universe u

variable {K₀ Q₀ : Type u} [Field K₀] [Group Q₀] [Fintype Q₀]
variable {code₀ : Option Q₀ → ℕ} [Fintype (Vertex code₀)] [DecidableEq (Vertex code₀)]

/-- The underlying automorphism functor is represented by the tensor product
coordinate algebra. Its group operation on points is the twisted convolution. -/
def coordinatePointsIso (c : Cocycle K₀ Q₀ m) (hcode : Injective code₀) :
    coyoneda.obj (Opposite.op (CommAlgCat.of K₀ (CoordinateRing K₀ Q₀ m))) ≅
      automorphismFunctor c hm hcode ⋙ forget GrpCat := by
  let coord := CommAlgCat.of K₀ (CoordinateRing K₀ Q₀ m)
  have h : coyoneda.obj (Opposite.op coord) ≅ cocycleFunctor c hm hcode ⋙ forget GrpCat := by
    refine NatIso.ofComponents (fun (S : CommAlgCat.{u} K₀) => Equiv.toIso
      (({ toFun := fun f => f.hom
          invFun := CommAlgCat.ofHom
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } : (coord ⟶ S) ≃
            (CoordinateRing K₀ Q₀ m →ₐ[K₀] S)).trans (coordinateData hm))) ?_
    intro S T g
    apply ConcreteCategory.hom_ext
    intro f
    change coordinateData hm (g.hom.comp f.hom) =
      pointHomTo c (algebraMap K₀ S) hm hcode g.hom.toRingHom
        (algebraMap K₀ T) (alg_comp g.hom) (coordinateData hm f.hom)
    rw [pointHomTo_apply, coordinateData_natural]
  exact h.trans (Functor.isoWhiskerRight (pointsIso c hm hcode) (forget GrpCat))

end Representation

end QuotientCoordinates

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedCocycleRingPoints
