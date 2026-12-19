/- GID: D5/S3/Arith/Lattices/CubeTilingWindows
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/CubeTilingWindows
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Discrete cube-tiling window realization and translation rigidity. -/

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Windows of discrete cube tilings

The signed faces and window blocks use arXiv:2611.12239v1, equations (2.1)
and (2.3). The periodic realization follows in the literature from
Kisielewicz, arXiv:2611.09844v1, Proposition 2.3(a,b), by matching the face
entry at label `b` and word `y` to codeword `vertex b - y.val + ones` at fleet
window origin `z - ones`. Here the extension is proved by splitting the
cover count along one coordinate.
-/

open scoped BigOperators

namespace CubeTilingWindows

abbrev Point (d : ℕ) := Fin d → ℤ
abbrev Bits (d : ℕ) := Fin d → Fin 2
abbrev FaceWord (d : ℕ) := {y : Point d // ∀ i, -1 ≤ y i ∧ y i ≤ 1}

variable {d : ℕ}

def vertex (b : Bits d) : Point d := fun i => (b i).val

private theorem vertex_bounds (b : Bits d) (i : Fin d) :
    0 ≤ vertex b i ∧ vertex b i ≤ 1 := by
  have h := (b i).isLt
  unfold vertex
  omega

def ones : Point d := fun _ => 1

private def flip (b : Bits d) : Bits d := fun i =>
  ⟨1 - (b i).val, by omega⟩

private theorem vertex_flip (b : Bits d) : vertex (flip b) = ones - vertex b := by
  funext i
  change ((1 - (b i).val : ℕ) : ℤ) = 1 - (b i).val
  have h := (b i).isLt
  omega

/-- Every integer point has a unique bit-vector remainder modulo the tile origins. -/
def IsTiling (T : Set (Point d)) : Prop :=
  ∀ x : Point d, ∃! b : Bits d, x - vertex b ∈ T

noncomputable def remainder {T : Set (Point d)} (hT : IsTiling T) (x : Point d) :
    Bits d := Classical.choose (hT x)

private theorem remainder_spec {T : Set (Point d)} (hT : IsTiling T) (x : Point d) :
    x - vertex (remainder hT x) ∈ T ∧
      ∀ b : Bits d, x - vertex b ∈ T → b = remainder hT x :=
  Classical.choose_spec (hT x)

/-- The face of the binary cube cut out by a signed displacement. -/
def face (y : FaceWord d) : Set (Point d) :=
  {u | ∀ i, (0 ≤ u i ∧ u i ≤ 1) ∧ (0 ≤ u i + y.val i ∧ u i + y.val i ≤ 1)}

private theorem face_injective : Function.Injective (face (d := d)) := by
  intro y w heq
  apply Subtype.ext
  funext i
  let lower (v : FaceWord d) : Point d := fun j => max 0 (-v.val j)
  let upper (v : FaceWord d) : Point d := fun j => min 1 (1 - v.val j)
  have hl (v : FaceWord d) : lower v ∈ face v := by
    intro j
    have hv := v.property j
    change (0 ≤ max 0 (-v.val j) ∧ max 0 (-v.val j) ≤ 1) ∧
      (0 ≤ max 0 (-v.val j) + v.val j ∧ max 0 (-v.val j) + v.val j ≤ 1)
    omega
  have hu (v : FaceWord d) : upper v ∈ face v := by
    intro j
    have hv := v.property j
    change (0 ≤ min 1 (1 - v.val j) ∧ min 1 (1 - v.val j) ≤ 1) ∧
      (0 ≤ min 1 (1 - v.val j) + v.val j ∧ min 1 (1 - v.val j) + v.val j ≤ 1)
    omega
  have hly : lower y ∈ face w := heq ▸ hl y
  have huy : upper y ∈ face w := heq ▸ hu y
  have hlw : lower w ∈ face y := heq.symm ▸ hl w
  have huw : upper w ∈ face y := heq.symm ▸ hu w
  have a := (hly i).2
  have b := (huy i).2
  have c := (hlw i).2
  have e := (huw i).2
  dsimp [lower, upper] at a b c e
  omega

abbrev FaceBlock (d : ℕ) := Set (Set (Point d))

/-- A block consists of actual geometric faces and partitions the binary cube. -/
def IsFacePartition (B : FaceBlock d) : Prop :=
  B ⊆ Set.range face ∧
    ∀ u : Bits d, ∃! F : Set (Point d), F ∈ B ∧ vertex u ∈ F

/-- The block at the point `z + vertex b`, as a set of geometric faces. -/
def windowBlock (T : Set (Point d)) (z : Point d) (b : Bits d) : FaceBlock d :=
  face '' {y : FaceWord d | z + vertex b - y.val ∈ T}

/-- The unindexed collection of the window blocks. -/
def windowPartition (T : Set (Point d)) (z : Point d) : Set (FaceBlock d) :=
  Set.range (windowBlock T z)

@[simp] private theorem face_mem_windowBlock (T : Set (Point d)) (z : Point d) (b : Bits d)
    (y : FaceWord d) : face y ∈ windowBlock T z b ↔ z + vertex b - y.val ∈ T := by
  constructor
  · rintro ⟨w, hw, heq⟩
    rwa [face_injective heq] at hw
  · intro hy
    exact ⟨y, hy, rfl⟩

private def SameBlock (T : Set (Point d)) (z : Point d) (y w : FaceWord d) : Prop :=
  ∃ b : Bits d, face y ∈ windowBlock T z b ∧ face w ∈ windowBlock T z b

/-- The literal same-block criterion for a window in a discrete cube tiling. -/
private theorem sameBlock_iff {T : Set (Point d)} (hT : IsTiling T)
    (z : Point d) (y w : FaceWord d) :
    SameBlock T z y w ↔
      remainder hT (z + ones - y.val) = remainder hT (z + ones - w.val) := by
  simp only [SameBlock, face_mem_windowBlock]
  have window (v : FaceWord d) (b : Bits d) :
      z + vertex b - v.val = (z + ones - v.val) - vertex (flip b) := by
    rw [vertex_flip]
    abel
  constructor
  · rintro ⟨b, hy, hw⟩
    rw [window] at hy hw
    exact ((remainder_spec hT _).2 _ hy).symm.trans ((remainder_spec hT _).2 _ hw)
  · intro h
    let b := remainder hT (z + ones - y.val)
    have window' (v : FaceWord d) :
        z + vertex (flip b) - v.val = (z + ones - v.val) - vertex b := by
      rw [vertex_flip]
      abel
    refine ⟨flip b, ?_, ?_⟩
    · rw [window']
      exact (remainder_spec hT _).1
    · rw [window', show b = remainder hT (z + ones - w.val) from h]
      exact (remainder_spec hT _).1

private def ShiftInvariant (T : Set (Point d)) : Prop :=
  ∀ z z' : Point d, SameBlock T z = SameBlock T z'

private theorem window_eq_iff {T : Set (Point d)} (hT : IsTiling T) (z z' : Point d) :
    SameBlock T z = SameBlock T z' ↔
      ∀ y w : FaceWord d,
        (remainder hT (z + ones - y.val) = remainder hT (z + ones - w.val)) ↔
        (remainder hT (z' + ones - y.val) = remainder hT (z' + ones - w.val)) := by
  constructor
  · intro h y w
    rw [← sameBlock_iff, ← sameBlock_iff, h]
  · intro h
    funext y w
    exact propext ((sameBlock_iff hT z y w).trans ((h y w).trans (sameBlock_iff hT z' y w).symm))

/-- The additive subgroup of shifts preserving a function everywhere. -/
def periods {α : Type*} (f : Point d → α) : AddSubgroup (Point d) where
  carrier := {h | ∀ x, f (x + h) = f x}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    change f (x + (a + b)) = f x
    rw [← add_assoc, hb (x + a), ha x]
  neg_mem' := by
    intro a ha x
    change f (x + -a) = f x
    have h := ha (x + -a)
    rwa [add_assoc, neg_add_cancel, add_zero, eq_comm] at h

private noncomputable def origin {T : Set (Point d)} (hT : IsTiling T) (x : Point d) : Point d :=
  x - vertex (remainder hT x)

private theorem origin_mem {T : Set (Point d)} (hT : IsTiling T) (x : Point d) :
    origin hT x ∈ T := (remainder_spec hT x).1

private def zeroBits : Bits d := fun _ => 0

private theorem vertex_zeroBits : vertex (zeroBits (d := d)) = 0 := rfl

private theorem remainder_at_origin {T : Set (Point d)} (hT : IsTiling T)
    {x : Point d} (hx : x ∈ T) : remainder hT x = zeroBits :=
  ((remainder_spec hT x).2 _ (by simpa only [vertex_zeroBits, sub_zero] using hx)).symm

private theorem origin_of_mem {T : Set (Point d)} (hT : IsTiling T)
    {x : Point d} (hx : x ∈ T) : origin hT x = x := by
  rw [origin, remainder_at_origin hT hx, vertex_zeroBits, sub_zero]

private theorem short_period {T : Set (Point d)} (hT : IsTiling T) (hs : ShiftInvariant T)
    (v : Point d) (hv : ∀ i, -2 ≤ v i ∧ v i ≤ 2) {a : Point d}
    (ha : remainder hT (a + v) = remainder hT a) :
    v ∈ periods (remainder hT) := by
  let y : FaceWord d := ⟨fun i => max (-1) (min 1 (v i)), fun i => by
    constructor
    · exact le_max_left _ _
    · exact max_le (by omega) (min_le_left _ _)⟩
  let w : FaceWord d := ⟨y.val - v, fun i => by
    obtain ⟨hl, hu⟩ := hv i
    change -1 ≤ max (-1) (min 1 (v i)) - v i ∧ max (-1) (min 1 (v i)) - v i ≤ 1
    omega⟩
  have left (x : Point d) : x - ones + y.val + ones - y.val = x := by abel
  have right (x : Point d) : x - ones + y.val + ones - w.val = x + v := by
    change x - ones + y.val + ones - (y.val - v) = x + v
    abel
  intro x
  have h := (window_eq_iff hT _ _).mp (hs (a - ones + y.val) (x - ones + y.val)) y w
  rw [left, right, left, right] at h
  exact (h.mp ha.symm).symm

/-- A nearest-neighbor step changes exactly one coordinate by one unit. -/
private def Neighbor (x y : Point d) : Prop :=
  ∃ i : Fin d, y = x + Pi.single i 1 ∨ y = x + Pi.single i (-1)

private theorem single_path (x : Point d) (i : Fin d) (n : ℤ) :
    Relation.ReflTransGen Neighbor x (x + Pi.single i n) := by
  induction n using Int.induction_on with
  | zero => simpa only [Pi.single_zero, add_zero] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen Neighbor x x)
  | succ n ih =>
      apply ih.tail
      exact ⟨i, Or.inl (by rw [Pi.single_add, add_assoc])⟩
  | pred n ih =>
      apply ih.tail
      exact ⟨i, Or.inr (by rw [sub_eq_add_neg, Pi.single_add, add_assoc])⟩

private theorem nearestNeighbor_path (x y : Point d) : Relation.ReflTransGen Neighbor x y := by
  classical
  let v := y - x
  have paths (s : Finset (Fin d)) :
      Relation.ReflTransGen Neighbor x (x + ∑ i ∈ s, Pi.single i (v i)) := by
    induction s using Finset.induction_on with
    | empty => simp [Relation.ReflTransGen.refl]
    | insert i s hi ih =>
        rw [Finset.sum_insert hi]
        convert ih.trans (single_path _ i (v i)) using 1
        abel
  have hsum : (∑ i : Fin d, Pi.single i (v i)) = v := Finset.univ_sum_single v
  have h := paths Finset.univ
  rwa [hsum, show x + v = y by dsimp [v]; abel] at h

private theorem neighbor_bounds {x y : Point d} (h : Neighbor x y) (i : Fin d) :
    -1 ≤ y i - x i ∧ y i - x i ≤ 1 := by
  obtain ⟨j, rfl | rfl⟩ := h <;>
    by_cases hij : i = j <;> simp [Pi.add_apply, hij]

private theorem projected_step {T : Set (Point d)} (hT : IsTiling T)
    (hs : ShiftInvariant T) {x y : Point d} (h : Neighbor x y) :
    origin hT y - origin hT x ∈ periods (remainder hT) := by
  refine short_period hT hs _ ?_ (a := origin hT x) ?_
  · intro i
    have he := neighbor_bounds h i
    have hx := vertex_bounds (remainder hT x) i
    have hy := vertex_bounds (remainder hT y) i
    change -2 ≤ (y i - vertex (remainder hT y) i) - (x i - vertex (remainder hT x) i) ∧
      (y i - vertex (remainder hT y) i) - (x i - vertex (remainder hT x) i) ≤ 2
    omega
  · rw [show origin hT x + (origin hT y - origin hT x) = origin hT y by abel,
      remainder_at_origin hT (origin_mem hT y), remainder_at_origin hT (origin_mem hT x)]

/-- Projecting a coordinate path onto the tile origins yields a period displacement. -/
private theorem projected_path {T : Set (Point d)} (hT : IsTiling T)
    (hs : ShiftInvariant T) {x y : Point d} (h : Relation.ReflTransGen Neighbor x y) :
    origin hT y - origin hT x ∈ periods (remainder hT) := by
  induction h with
  | refl => rw [sub_self]; exact (periods (remainder hT)).zero_mem
  | @tail b c _ hbc ih =>
      rw [show origin hT c - origin hT x =
        (origin hT c - origin hT b) + (origin hT b - origin hT x) by abel]
      exact (periods (remainder hT)).add_mem (projected_step hT hs hbc) ih

def IsCoset (T : Set (Point d)) (t : Point d) (H : AddSubgroup (Point d)) : Prop :=
  ∀ x, x ∈ T ↔ x - t ∈ H

private theorem coset_of_invariance {T : Set (Point d)} (hT : IsTiling T)
    (hs : ShiftInvariant T) {t : Point d} (ht : t ∈ T) :
    IsCoset T t (periods (remainder hT)) := by
  intro x
  constructor
  · intro hx
    simpa only [origin_of_mem hT ht, origin_of_mem hT hx]
      using projected_path hT hs (nearestNeighbor_path t x)
  · intro hx
    have h := hx t
    change remainder hT (t + (x - t)) = remainder hT t at h
    rw [show t + (x - t) = x by abel, remainder_at_origin hT ht] at h
    simpa only [h, vertex_zeroBits, sub_zero] using (remainder_spec hT x).1

private theorem remainder_eq_iff_sub_mem {T : Set (Point d)} (hT : IsTiling T)
    {t : Point d} {H : AddSubgroup (Point d)} (hC : IsCoset T t H)
    (x y : Point d) : remainder hT x = remainder hT y ↔ x - y ∈ H := by
  constructor
  · intro h
    have hx := (hC _).mp (remainder_spec hT x).1
    have hy := (hC _).mp (remainder_spec hT y).1
    rw [h] at hx
    convert H.sub_mem hx hy using 1
    abel
  · intro h
    have hy := (hC _).mp (remainder_spec hT y).1
    have hx : x - vertex (remainder hT y) ∈ T := (hC _).mpr (by
      convert H.add_mem h hy using 1
      abel)
    exact ((remainder_spec hT x).2 _ hx).symm

private theorem invariant_of_coset {T : Set (Point d)} (hT : IsTiling T)
    {t : Point d} {H : AddSubgroup (Point d)} (hC : IsCoset T t H) : ShiftInvariant T := by
  intro z z'
  apply (window_eq_iff hT z z').mpr
  intro y w
  rw [remainder_eq_iff_sub_mem hT hC, remainder_eq_iff_sub_mem hT hC,
    show (z + ones - y.val) - (z + ones - w.val) = w.val - y.val by abel,
    show (z' + ones - y.val) - (z' + ones - w.val) = w.val - y.val by abel]

private theorem periods_of_coset {T : Set (Point d)} (hT : IsTiling T)
    {t : Point d} {H : AddSubgroup (Point d)} (hC : IsCoset T t H) :
    periods (remainder hT) = H ∧ periods (fun x => x ∈ T) = H := by
  constructor
  · ext h
    change (∀ x, remainder hT (x + h) = remainder hT x) ↔ h ∈ H
    simp only [remainder_eq_iff_sub_mem hT hC, add_sub_cancel_left]
    exact ⟨fun h => h 0, fun h _ => h⟩
  · ext h
    change (∀ x, (x + h ∈ T) = (x ∈ T)) ↔ h ∈ H
    constructor
    · intro hp
      have ht : t ∈ T := (hC _).mpr (by rw [sub_self]; exact H.zero_mem)
      have hm := (hC _).mp (Eq.mpr (hp t) ht)
      rwa [add_sub_cancel_left] at hm
    · intro hh x
      apply propext
      rw [hC (x + h), hC x, show x + h - t = (x - t) + h by abel]
      exact ⟨fun hm => by simpa using H.sub_mem hm hh, fun hm => H.add_mem hm hh⟩

private theorem index_of_coset {T : Set (Point d)} (hT : IsTiling T)
    {t : Point d} {H : AddSubgroup (Point d)} (hC : IsCoset T t H) :
    H.index = 2 ^ d := by
  classical
  let q := QuotientAddGroup.mk' H
  let f : Bits d → Point d ⧸ H := fun b => q (t + vertex b)
  have hf : Function.Bijective f := by
    constructor
    · intro b c heq
      have hb : remainder hT (t + vertex b) = b := by
        symm
        apply (remainder_spec hT _).2
        rw [add_sub_cancel_right, hC t, sub_self]
        exact H.zero_mem
      have hc : remainder hT (t + vertex c) = c := by
        symm
        apply (remainder_spec hT _).2
        rw [add_sub_cancel_right, hC t, sub_self]
        exact H.zero_mem
      have he := (remainder_eq_iff_sub_mem hT hC _ _).mpr
        (QuotientAddGroup.eq_iff_sub_mem.mp heq)
      rwa [hb, hc] at he
    · intro z
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H z
      refine ⟨remainder hT x, ?_⟩
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have hm := H.neg_mem ((hC _).mp (remainder_spec hT x).1)
      convert hm using 1
      abel
  rw [AddSubgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_fin]

/-- A tiling has shift-independent unindexed face partitions exactly when its origins
are a coset of an index-`2^d` additive subgroup. This holds also for `d = 0`. -/
private theorem sameBlock_invariant_iff_coset {T : Set (Point d)} (hT : IsTiling T) :
    ShiftInvariant T ↔ ∃ (t : Point d) (H : AddSubgroup (Point d)),
      IsCoset T t H ∧ H.index = 2 ^ d := by
  constructor
  · intro hs
    have hC := coset_of_invariance hT hs (origin_mem hT 0)
    exact ⟨origin hT 0, periods (remainder hT), hC, index_of_coset hT hC⟩
  · rintro ⟨t, H, hC, _⟩
    exact invariant_of_coset hT hC

/-- The index gives a positive common multiple of the coordinate unit vectors. -/
private theorem coordinate_multiples_of_coset {T : Set (Point d)} (hT : IsTiling T)
    {t : Point d} {H : AddSubgroup (Point d)} (hC : IsCoset T t H) :
    0 < (2 : ℕ) ^ d ∧ ∀ i : Fin d, (2 ^ d : ℕ) • Pi.single i (1 : ℤ) ∈ H := by
  refine ⟨pow_pos (by decide) _, fun i => ?_⟩
  rw [← index_of_coset hT hC]
  exact H.nsmul_index_mem _

private theorem bit_bounds (b : Bits d) (i : Fin d) :
    0 ≤ vertex b i ∧ vertex b i ≤ 1 := by
  have h := (b i).isLt
  unfold vertex
  omega

private theorem vertex_inj : Function.Injective (vertex (d := d)) := by
  intro u v h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  change ((u i).val : ℤ) = ((v i).val : ℤ) at hi
  exact_mod_cast hi

private def bitsOf (x : Point d) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : Bits d := fun i =>
  ⟨(x i).toNat, by have := hx i; omega⟩

private theorem vertex_bitsOf (x : Point d) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    vertex (bitsOf x hx) = x := by
  funext i
  change ((x i).toNat : ℤ) = x i
  exact Int.toNat_of_nonneg (hx i).1

private def faceDiff (v u : Bits d) : FaceWord d :=
  ⟨vertex v - vertex u, fun i => by
    have := bit_bounds v i
    have := bit_bounds u i
    change -1 ≤ vertex v i - vertex u i ∧ vertex v i - vertex u i ≤ 1
    omega⟩

private theorem mem_faceDiff (v u : Bits d) : vertex u ∈ face (faceDiff v u) := by
  intro i
  refine ⟨bit_bounds u i, ?_⟩
  change 0 ≤ vertex u i + (vertex v i - vertex u i) ∧
    vertex u i + (vertex v i - vertex u i) ≤ 1
  have := bit_bounds v i
  omega

private theorem face_through_vertex (u : Bits d) (y : FaceWord d)
    (hy : vertex u ∈ face y) : ∃! v : Bits d, faceDiff v u = y := by
  let v := bitsOf (vertex u + y.val) (fun i => (hy i).2)
  have hv : vertex v = vertex u + y.val := vertex_bitsOf _ _
  refine ⟨v, ?_, ?_⟩
  · apply Subtype.ext
    change vertex v - vertex u = y.val
    rw [hv]
    abel
  · intro w hw
    have hw' : vertex w - vertex u = y.val := congrArg Subtype.val hw
    apply vertex_inj
    rw [hv, ← hw']
    abel

private theorem windowBlock_isFacePartition {T : Set (Point d)} (hT : IsTiling T)
    (z : Point d) (b : Bits d) : IsFacePartition (windowBlock T z b) := by
  refine ⟨?_, ?_⟩
  · rintro F ⟨y, _, rfl⟩
    exact ⟨y, rfl⟩
  · intro u
    obtain ⟨v, hv, huniq⟩ := hT (z + vertex b + vertex u)
    have eqn (w : Bits d) :
        z + vertex b - (faceDiff w u).val = z + vertex b + vertex u - vertex w := by
      change z + vertex b - (vertex w - vertex u) = _
      abel
    refine ⟨face (faceDiff v u), ⟨?_, mem_faceDiff v u⟩, ?_⟩
    · rw [face_mem_windowBlock, eqn]
      exact hv
    · rintro F ⟨⟨y, hy, rfl⟩, hu⟩
      obtain ⟨w, rfl, _⟩ := face_through_vertex u y hu
      change z + vertex b - (faceDiff w u).val ∈ T at hy
      rw [eqn] at hy
      rw [huniq w hy]

private theorem flip_flip (b : Bits d) : flip (flip b) = b := by
  apply vertex_inj
  rw [vertex_flip, vertex_flip]
  abel

private theorem face_mem_unique_windowBlock {T : Set (Point d)} (hT : IsTiling T)
    (z : Point d) (y : FaceWord d) : ∃! b : Bits d, face y ∈ windowBlock T z b := by
  obtain ⟨v, hv, huniq⟩ := hT (z + ones - y.val)
  have eqn (b : Bits d) :
      z + vertex b - y.val = z + ones - y.val - vertex (flip b) := by
    rw [vertex_flip]
    abel
  refine ⟨flip v, ?_, ?_⟩
  · change face y ∈ windowBlock T z (flip v)
    rwa [face_mem_windowBlock, eqn, flip_flip]
  · intro b hb
    change face y ∈ windowBlock T z b at hb
    rw [face_mem_windowBlock, eqn] at hb
    simpa only [flip_flip] using congrArg flip (huniq _ hb)

private theorem windowBlock_injective {T : Set (Point d)} (hT : IsTiling T) (z : Point d) :
    Function.Injective (windowBlock T z) := by
  intro b c heq
  obtain ⟨F, ⟨hF, _⟩, _⟩ := (windowBlock_isFacePartition hT z b).2 (fun _ => 0)
  obtain ⟨y, hy, rfl⟩ := hF
  have hb : face y ∈ windowBlock T z b := (face_mem_windowBlock T z b y).mpr hy
  have hc : face y ∈ windowBlock T z c := heq ▸ hb
  obtain ⟨_, _, huniq⟩ := face_mem_unique_windowBlock hT z y
  exact (huniq _ hb).trans (huniq _ hc).symm

private theorem face_mem_unique_windowPartition {T : Set (Point d)} (hT : IsTiling T)
    (z : Point d) (y : FaceWord d) :
    ∃! B : FaceBlock d, B ∈ windowPartition T z ∧ face y ∈ B := by
  obtain ⟨b, hb, huniq⟩ := face_mem_unique_windowBlock hT z y
  refine ⟨windowBlock T z b, ⟨⟨b, rfl⟩, hb⟩, ?_⟩
  rintro B ⟨⟨c, rfl⟩, hc⟩
  rw [huniq c hc]

/-- Equal candidate origins must have equal membership entries. -/
def Compatible (P : Bits d → FaceBlock d) : Prop :=
  ∀ b c : Bits d, ∀ y w : FaceWord d,
    vertex b - y.val = vertex c - w.val → (face y ∈ P b ↔ face w ∈ P c)

/-- Periodicity by every vector in `4ℤ^d`. -/
def FourPeriodic {α : Type*} (f : Point d → α) : Prop :=
  ∀ x k : Point d, f (x + (4 : ℤ) • k) = f x

private theorem periodic_eq_of_mod {α : Type*} {f : Point d → α} (hf : FourPeriodic f)
    (x y : Point d) (h : ∀ i, x i % 4 = y i % 4) : f x = f y := by
  let k : Point d := fun i => x i / 4 - y i / 4
  have heq : x = y + (4 : ℤ) • k := by
    funext i
    change x i = y i + 4 * (x i / 4 - y i / 4)
    have := h i
    omega
  rw [heq, hf]

/-- The integer-valued cover count for a candidate origin weight function. -/
private def coverCount (f : Point d → ℤ) (x : Point d) : ℤ :=
  ∑ v : Bits d, f (x - vertex v)

private theorem coverCount_periodic {f : Point d → ℤ} (hf : FourPeriodic f) :
    FourPeriodic (coverCount f) := by
  intro x k
  unfold coverCount
  apply Finset.sum_congr rfl
  intro v _
  rw [show x + (4 : ℤ) • k - vertex v = x - vertex v + (4 : ℤ) • k by abel, hf]

private def toggle (i : Fin d) (v : Bits d) : Bits d :=
  Function.update v i (if v i = 0 then 1 else 0)

private theorem toggle_involutive (i : Fin d) : Function.Involutive (toggle i) := by
  intro v
  funext j
  by_cases h : j = i
  · subst j
    have hv : v i = 0 ∨ v i = 1 := by
      have := (v i).isLt
      have hv' : (v i).val = 0 ∨ (v i).val = 1 := by omega
      exact hv'.imp Fin.ext Fin.ext
    rcases hv with hv | hv <;> simp [toggle, hv]
  · simp [toggle, Function.update_of_ne h]

private theorem coverCount_split (f : Point d → ℤ) (i : Fin d) (x : Point d) (s : ℤ) :
    let g := fun t : ℤ =>
      ∑ v : Bits d, if v i = 0 then f (Function.update x i t - vertex v) else 0
    coverCount f (Function.update x i s) = g s + g (s - 1) := by
  classical
  dsimp only
  let upper := fun v : Bits d =>
    if v i = 0 then 0 else f (Function.update x i s - vertex v)
  have hsplit :
      coverCount f (Function.update x i s) =
        (∑ v : Bits d, if v i = 0 then f (Function.update x i s - vertex v) else 0)
          + ∑ v : Bits d, upper v := by
    unfold coverCount
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v i = 0 <;> simp [upper, hv]
  rw [hsplit]
  congr 1
  let e : Bits d ≃ Bits d := Function.Involutive.toPerm (toggle i) (toggle_involutive i)
  rw [← e.sum_comp upper]
  apply Finset.sum_congr rfl
  intro v _
  change upper (toggle i v) = _
  by_cases hv : v i = 0
  · have heq : Function.update x i s - vertex (toggle i v) =
        Function.update x i (s - 1) - vertex v := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [vertex, toggle, hv]
      · simp [vertex, toggle, Function.update_of_ne hj]
    simpa [upper, toggle, hv] using congrArg f heq
  · simp [upper, toggle, hv]

/-- With the other coordinates fixed, (C(3)=C(2)-C(1)+C(0)). -/
private theorem coverCount_at_three {f : Point d → ℤ} (hf : FourPeriodic f) (i : Fin d)
    (x : Point d) :
    coverCount f (Function.update x i 3) =
      coverCount f (Function.update x i 2) - coverCount f (Function.update x i 1) +
        coverCount f (Function.update x i 0) := by
  classical
  rw [coverCount_split f i x 3, coverCount_split f i x 2,
    coverCount_split f i x 1, coverCount_split f i x 0]
  let g := fun t : ℤ =>
    ∑ v : Bits d, if v i = 0 then f (Function.update x i t - vertex v) else 0
  have hg : g (0 - 1) = g 3 := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v i = 0
    · simp only [hv, ite_true]
      apply periodic_eq_of_mod hf
      intro j
      have hb := bit_bounds v j
      by_cases hj : j = i
      · subst j
        change (Function.update x i (0 - 1) i - vertex v i) % 4 =
          (Function.update x i 3 i - vertex v i) % 4
        rw [Function.update_self, Function.update_self]
        omega
      · change (Function.update x i (0 - 1) j - vertex v j) % 4 =
          (Function.update x i 3 j - vertex v j) % 4
        simp [Function.update_of_ne hj]
    · simp [hv]
  change g 3 + g (3 - 1) = g 2 + g (2 - 1) - (g 1 + g (1 - 1)) + (g 0 + g (0 - 1))
  rw [hg]
  change g 3 + g 2 = g 2 + g 1 - (g 1 + g 0) + (g 0 + g 3)
  abel

private theorem coverCount_eq_one {f : Point d → ℤ} (hf : FourPeriodic f)
    (hinner : ∀ x : Point d, (∀ i, 0 ≤ x i ∧ x i ≤ 2) → coverCount f x = 1)
    (x : Point d) : coverCount f x = 1 := by
  classical
  have extend (S : Finset (Fin d)) : ∀ p : Point d, (∀ i, 0 ≤ p i ∧ p i ≤ 3) →
      (∀ i, i ∉ S → p i ≤ 2) → coverCount f p = 1 := by
    induction S using Finset.induction_on with
    | empty =>
        intro p hp hsmall
        exact hinner p (fun i => ⟨(hp i).1, hsmall i (by simp)⟩)
    | insert i S hi ih =>
        intro p hp hsmall
        have replace (s : ℤ) (hs : 0 ≤ s ∧ s ≤ 2) :
            coverCount f (Function.update p i s) = 1 := by
          apply ih
          · intro j
            by_cases hj : j = i
            · subst j
              have hs' : 0 ≤ s ∧ s ≤ 3 := by omega
              simpa only [Function.update_self] using hs'
            · simpa only [Function.update_of_ne hj] using hp j
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa only [Function.update_self] using hs.2
            · rw [Function.update_of_ne hji]
              exact hsmall j (by simpa [Finset.mem_insert, hji] using hj)
        by_cases hthree : p i = 3
        · have heq : Function.update p i 3 = p := by rw [← hthree, Function.update_eq_self]
          rw [← heq, coverCount_at_three hf, replace 2 (by omega), replace 1 (by omega),
            replace 0 (by omega)]
          norm_num
        · apply ih p hp
          intro j hj
          by_cases hji : j = i
          · subst j
            have := hp i
            omega
          · exact hsmall j (by simpa [Finset.mem_insert, hji] using hj)
  let p : Point d := fun i => x i % 4
  have hpx : coverCount f x = coverCount f p :=
    periodic_eq_of_mod (coverCount_periodic hf) _ _ (fun i => by simp [p])
  rw [hpx]
  exact extend Finset.univ p (fun i => by dsimp [p]; omega) (by simp)

private def originResidue (x : Point d) : Point d := fun i => (x i + 1) % 4 - 1

private theorem difference_bounds (b : Bits d) (y : FaceWord d) (i : Fin d) :
    -1 ≤ (vertex b - y.val) i ∧ (vertex b - y.val) i ≤ 2 := by
  have := bit_bounds b i
  have := y.property i
  change -1 ≤ vertex b i - y.val i ∧ vertex b i - y.val i ≤ 2
  omega

private theorem originResidue_of_difference (b : Bits d) (y : FaceWord d) :
    originResidue (vertex b - y.val) = vertex b - y.val := by
  funext i
  have := difference_bounds b y i
  unfold originResidue
  omega

private theorem originResidue_decompose (x : Point d) :
    ∃ (b : Bits d) (y : FaceWord d), originResidue x = vertex b - y.val := by
  let r := originResidue x
  let b : Bits d := fun i => if r i = 2 then 1 else 0
  let y : FaceWord d := ⟨vertex b - r, fun i => by
    have hr : -1 ≤ r i ∧ r i ≤ 2 := by dsimp [r, originResidue]; omega
    change -1 ≤ vertex b i - r i ∧ vertex b i - r i ≤ 1
    by_cases h : r i = 2
    · simp [vertex, b, h]
    · simp [vertex, b, h]
      omega⟩
  refine ⟨b, y, ?_⟩
  change r = vertex b - (vertex b - r)
  abel

/-- An origin is present if any entry at its canonical residue is present. -/
private def periodicOrigins (P : Bits d → FaceBlock d) : Set (Point d) :=
  {x | ∃ (b : Bits d) (y : FaceWord d), originResidue x = vertex b - y.val ∧ face y ∈ P b}

private theorem periodicOrigins_periodic (P : Bits d → FaceBlock d) :
    FourPeriodic (fun x => x ∈ periodicOrigins P) := by
  intro x k
  have hr : originResidue (x + (4 : ℤ) • k) = originResidue x := by
    funext i
    change (x i + 4 * k i + 1) % 4 - 1 = (x i + 1) % 4 - 1
    omega
  change (∃ (b : Bits d) (y : FaceWord d),
      originResidue (x + (4 : ℤ) • k) = vertex b - y.val ∧ face y ∈ P b) =
    (∃ (b : Bits d) (y : FaceWord d), originResidue x = vertex b - y.val ∧ face y ∈ P b)
  rw [hr]

private theorem difference_mem_periodicOrigins {P : Bits d → FaceBlock d} (hP : Compatible P)
    (b : Bits d) (y : FaceWord d) :
    vertex b - y.val ∈ periodicOrigins P ↔ face y ∈ P b := by
  change (∃ (c : Bits d) (w : FaceWord d),
    originResidue (vertex b - y.val) = vertex c - w.val ∧ face w ∈ P c) ↔ _
  rw [originResidue_of_difference]
  constructor
  · rintro ⟨c, w, heq, hw⟩
    exact (hP b c y w heq).mpr hw
  · intro hy
    exact ⟨b, y, rfl, hy⟩

private theorem inner_decompose (x : Point d) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) :
    ∃ b u : Bits d, x = vertex b + vertex u := by
  let b : Bits d := fun i => if x i = 2 then 1 else 0
  have hu : ∀ i, 0 ≤ (x - vertex b) i ∧ (x - vertex b) i ≤ 1 := by
    intro i
    have := hx i
    change 0 ≤ x i - vertex b i ∧ x i - vertex b i ≤ 1
    by_cases h : x i = 2
    · simp [vertex, b, h]
    · simp [vertex, b, h]
      omega
  refine ⟨b, bitsOf _ hu, ?_⟩
  rw [vertex_bitsOf]
  abel

private theorem unique_faceDiff {B : FaceBlock d} (hB : IsFacePartition B) (u : Bits d) :
    ∃! v : Bits d, face (faceDiff v u) ∈ B := by
  obtain ⟨F, ⟨hFB, huF⟩, huniq⟩ := hB.2 u
  obtain ⟨y, rfl⟩ := hB.1 hFB
  obtain ⟨v, hv, hvuniq⟩ := face_through_vertex u y huF
  refine ⟨v, ?_, ?_⟩
  · change face (faceDiff v u) ∈ B
    rwa [hv]
  intro w hw
  exact hvuniq w (face_injective (huniq _ ⟨hw, mem_faceDiff w u⟩))

private theorem periodicOrigins_isTiling {P : Bits d → FaceBlock d} (hP : Compatible P)
    (hblocks : ∀ b, IsFacePartition (P b)) : IsTiling (periodicOrigins P) := by
  classical
  let f : Point d → ℤ := fun x => if x ∈ periodicOrigins P then 1 else 0
  have hf : FourPeriodic f := by
    intro x k
    have hp := periodicOrigins_periodic P x k
    change (x + (4 : ℤ) • k ∈ periodicOrigins P) = (x ∈ periodicOrigins P) at hp
    by_cases hx : x ∈ periodicOrigins P
    · have hshift : x + (4 : ℤ) • k ∈ periodicOrigins P := Eq.mpr hp hx
      simp only [f, hx, hshift, ite_true]
    · have hshift : x + (4 : ℤ) • k ∉ periodicOrigins P := fun h => hx (Eq.mp hp h)
      simp only [f, hx, hshift, ite_false]
  have hinner (x : Point d) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2) : coverCount f x = 1 := by
    obtain ⟨b, u, rfl⟩ := inner_decompose x hx
    obtain ⟨v, hv, hvuniq⟩ := unique_faceDiff (hblocks b) u
    have test (w : Bits d) : vertex b + vertex u - vertex w ∈ periodicOrigins P ↔
        face (faceDiff w u) ∈ P b := by
      rw [← difference_mem_periodicOrigins hP b (faceDiff w u)]
      change vertex b + vertex u - vertex w ∈ periodicOrigins P ↔
        vertex b - (vertex w - vertex u) ∈ periodicOrigins P
      rw [show vertex b + vertex u - vertex w = vertex b - (vertex w - vertex u) by abel]
    unfold coverCount
    rw [Finset.sum_eq_single v]
    · simp [f, (test v).mpr hv]
    · intro w _ hw
      have hn : vertex b + vertex u - vertex w ∉ periodicOrigins P :=
        fun h => hw (hvuniq w ((test w).mp h))
      simp [f, hn]
    · simp
  intro x
  have hcount := coverCount_eq_one hf hinner x
  change (∑ v : Bits d, if x - vertex v ∈ periodicOrigins P then (1 : ℤ) else 0) = 1 at hcount
  rw [Finset.sum_boole] at hcount
  have hc : (Finset.univ.filter (fun v : Bits d => x - vertex v ∈ periodicOrigins P)).card = 1 :=
    by exact_mod_cast hcount
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
    Finset.card_eq_one_iff_existsUnique.mp hc

/-- For each compatible labeling, the periodic extension realizes each block at zero. -/
private theorem periodicOrigins_realizes {P : Bits d → FaceBlock d} (hP : Compatible P)
    (hblocks : ∀ b, IsFacePartition (P b)) (b : Bits d) :
    windowBlock (periodicOrigins P) 0 b = P b := by
  ext F
  constructor
  · rintro ⟨y, hy, rfl⟩
    change 0 + vertex b - y.val ∈ periodicOrigins P at hy
    rw [zero_add] at hy
    exact (difference_mem_periodicOrigins hP b y).mp hy
  · intro hF
    obtain ⟨y, rfl⟩ := (hblocks b).1 hF
    rw [face_mem_windowBlock, zero_add, difference_mem_periodicOrigins hP]
    exact hF

/-- The labeling determines a unique periodic tiling of the entire lattice. -/
theorem compatible_unique_periodic {P : Bits d → FaceBlock d} (hP : Compatible P)
    (hblocks : ∀ b, IsFacePartition (P b)) :
    ∃! T : Set (Point d), IsTiling T ∧ FourPeriodic (fun x => x ∈ T) ∧
      ∀ b, windowBlock T 0 b = P b := by
  refine ⟨periodicOrigins P,
    ⟨periodicOrigins_isTiling hP hblocks, periodicOrigins_periodic P,
      periodicOrigins_realizes hP hblocks⟩, ?_⟩
  rintro T ⟨_, hperiod, hlabel⟩
  ext x
  let r := originResidue x
  have hmod : ∀ i, x i % 4 = r i % 4 := by
    intro i
    dsimp [r, originResidue]
    omega
  have hT : (x ∈ T) = (r ∈ T) := periodic_eq_of_mod hperiod x r hmod
  have hExt : (x ∈ periodicOrigins P) = (r ∈ periodicOrigins P) :=
    periodic_eq_of_mod (periodicOrigins_periodic P) x r hmod
  obtain ⟨b, y, hrepr⟩ := originResidue_decompose x
  change r = vertex b - y.val at hrepr
  rw [hT, hExt, hrepr, difference_mem_periodicOrigins hP, ← hlabel b,
    face_mem_windowBlock, zero_add]

/-- A bijective labeling of an unindexed collection with consistent origin entries. -/
def HasCompatibleLabeling (Q : Set (FaceBlock d)) : Prop :=
  ∃ P : Bits d → FaceBlock d, Function.Injective P ∧ Set.range P = Q ∧ Compatible P

/-- Compatibility is equivalent to literal equality with the unindexed window collection. -/
theorem compatibleLabeling_iff_realizable (Q : Set (FaceBlock d))
    (hQ : ∀ B ∈ Q, IsFacePartition B) :
    HasCompatibleLabeling Q ↔
      ∃ (T : Set (Point d)) (z : Point d), IsTiling T ∧ windowPartition T z = Q := by
  constructor
  · rintro ⟨P, _, hrange, hP⟩
    have hblocks (b : Bits d) : IsFacePartition (P b) := hQ _ (hrange ▸ ⟨b, rfl⟩)
    obtain ⟨T, ⟨hT, _, hlabel⟩, _⟩ := compatible_unique_periodic hP hblocks
    exact ⟨T, 0, hT, (congrArg Set.range (funext hlabel)).trans hrange⟩
  · rintro ⟨T, z, hT, hEq⟩
    refine ⟨windowBlock T z, windowBlock_injective hT z, hEq, ?_⟩
    intro b c y w heq
    simp only [face_mem_windowBlock]
    rw [show z + vertex b - y.val = z + vertex c - w.val by
      rw [add_sub_assoc, add_sub_assoc, heq]]

private theorem sameBlock_iff_shared {T : Set (Point d)} (z : Point d)
    (y w : FaceWord d) :
    SameBlock T z y w ↔ ∃ B ∈ windowPartition T z, face y ∈ B ∧ face w ∈ B := by
  constructor
  · rintro ⟨b, hy, hw⟩
    exact ⟨windowBlock T z b, ⟨b, rfl⟩, hy, hw⟩
  · rintro ⟨_, ⟨b, rfl⟩, hy, hw⟩
    exact ⟨b, hy, hw⟩

private theorem window_eq_iff_sameBlock {T : Set (Point d)} (hT : IsTiling T)
    (z z' : Point d) :
    windowPartition T z = windowPartition T z' ↔ SameBlock T z = SameBlock T z' := by
  constructor
  · intro h
    funext y w
    apply propext
    rw [sameBlock_iff_shared, sameBlock_iff_shared, h]
  · intro h
    have subset (a a' : Point d) (ha : SameBlock T a = SameBlock T a') :
        windowPartition T a ⊆ windowPartition T a' := by
      rintro B ⟨b, rfl⟩
      let B := windowBlock T a b
      have hB : IsFacePartition B := windowBlock_isFacePartition hT a b
      obtain ⟨F, ⟨hF, _⟩, _⟩ := hB.2 (fun _ => 0)
      obtain ⟨y, rfl⟩ := hB.1 hF
      obtain ⟨B', hB', unique⟩ := face_mem_unique_windowPartition hT a' y
      obtain ⟨b', rfl⟩ := hB'.1
      have hEq : B = windowBlock T a' b' := by
        ext F
        constructor
        · intro hmem
          obtain ⟨w, rfl⟩ := hB.1 hmem
          have hsame : SameBlock T a' y w := ha ▸ ⟨b, hF, hmem⟩
          obtain ⟨C, hC, hy, hw⟩ := (sameBlock_iff_shared a' y w).mp hsame
          rwa [unique C ⟨hC, hy⟩] at hw
        · intro hmem
          obtain ⟨w, rfl⟩ := (windowBlock_isFacePartition hT a' b').1 hmem
          have hsame : SameBlock T a y w := ha.symm ▸ ⟨b', hB'.2, hmem⟩
          obtain ⟨C, hC, hy, hw⟩ := (sameBlock_iff_shared a y w).mp hsame
          obtain ⟨D, _, huniq⟩ := face_mem_unique_windowPartition hT a y
          have heq : C = B := (huniq C ⟨hC, hy⟩).trans (huniq B ⟨⟨b, rfl⟩, hF⟩).symm
          rwa [heq] at hw
      change B ∈ windowPartition T a'
      exact ⟨b', hEq.symm⟩
    exact Set.Subset.antisymm (subset z z' h) (subset z' z h.symm)

/-- Equality of two literal unindexed collections is detected by pairwise remainder equality. -/
theorem windowPartition_eq_iff {T : Set (Point d)} (hT : IsTiling T) (z z' : Point d) :
    windowPartition T z = windowPartition T z' ↔
      ∀ y w : FaceWord d,
        (remainder hT (z + ones - y.val) = remainder hT (z + ones - w.val)) ↔
        (remainder hT (z' + ones - y.val) = remainder hT (z' + ones - w.val)) := by
  exact (window_eq_iff_sameBlock hT z z').trans (window_eq_iff hT z z')

/-- A discrete cube tiling has a constant unindexed window exactly for full-rank cosets. -/
theorem windowPartition_constant_iff_coset {T : Set (Point d)} (hT : IsTiling T) :
    (∀ z z' : Point d, windowPartition T z = windowPartition T z') ↔
      ∃ (t : Point d) (H : AddSubgroup (Point d)),
        IsCoset T t H ∧ H.index = 2 ^ d ∧ H = periods (remainder hT) ∧
          H = periods (fun x => x ∈ T) ∧
          (∀ i : Fin d, (2 ^ d : ℕ) • Pi.single i (1 : ℤ) ∈ H) := by
  constructor
  · intro h
    have hs : ShiftInvariant T := fun z z' => (window_eq_iff_sameBlock hT z z').mp (h z z')
    obtain ⟨t, H, hC, hIndex⟩ := (sameBlock_invariant_iff_coset hT).mp hs
    obtain ⟨hR, hTperiod⟩ := periods_of_coset hT hC
    exact ⟨t, H, hC, hIndex, hR.symm, hTperiod.symm, (coordinate_multiples_of_coset hT hC).2⟩
  · rintro ⟨t, H, hC, hIndex, _, _, _⟩ z z'
    exact (window_eq_iff_sameBlock hT z z').mpr
      ((sameBlock_invariant_iff_coset hT).mpr ⟨t, H, hC, hIndex⟩ z z')

end CubeTilingWindows
