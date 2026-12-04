/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9PairedStarAction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9PairedStarAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9PairedStarAction.claim; result=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9PairedStarAction.no_three_stars_of_cross_distance_six; claim=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/OpposingStars/Q9PairedStarAction.claim
   digest: The row 2370 affine action reduces arbitrary paired-star centers to two impossible representatives. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars.Q9ThreePairedStars
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized

/-! The three independent low-pair swaps, the cell-label permutations and
shore exchange act modulo common translation. Finite checks verify the
relative center candidates and their orbit witnesses. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.style.longLine false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars.Q9PairedStarAction


abbrev Word := BitVec 9
abbrev Label := Fin 3
abbrev Axis := Fin 9
abbrev Centers := Label → Word
abbrev LabelCode := Fin 6
abbrev LowSwaps := BitVec 3

open private coreAxes centerMask from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars.Q9ThreePairedStars

private abbrev masks : Label → Word := centerMask

def triple (x y : Word) : Centers := ![0, x, y]

def representative (mixed : Bool) : Centers :=
  if mixed then triple 63 86 else triple 39 30

def weight (x : Word) : Nat := x.cpop.toNat

def distance (x y : Word) : Nat := weight (x ^^^ y)

def opposite (c : Centers) (i : Label) : Word := c i ^^^ masks i

/-- The six directed, off-label distances; `opposite` specifies the pairing. -/
def OppositeSix (c : Centers) : Prop :=
  ∀ i j : Label, i ≠ j → distance (c i) (opposite c j) = 6

def DeltaSix (i j : Label) (delta : Word) : Prop :=
  weight (delta ^^^ masks i) = 6 ∧ weight (delta ^^^ masks j) = 6

instance (i j : Label) (delta : Word) : Decidable (DeltaSix i j delta) := by
  unfold DeltaSix
  infer_instance

theorem deltaSix_of_oppositeSix {c : Centers} (h : OppositeSix c)
    {i j : Label} (hij : i ≠ j) : DeltaSix i j (c i ^^^ c j) := by
  constructor
  · rw [BitVec.xor_comm (c i) (c j), BitVec.xor_assoc]
    exact h j i hij.symm
  · rw [BitVec.xor_assoc]
    exact h i j hij

/- The six label permutations, in lexicographic order. -/

def label (p : LabelCode) : Label → Label :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2],
    ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] p

def inverseCode (p : LabelCode) : LabelCode := ![0, 1, 2, 4, 3, 5] p

theorem label_left_inverse :
    ∀ (p : LabelCode) (i : Label), label (inverseCode p) (label p i) = i := by
  decide +kernel

theorem label_right_inverse :
    ∀ (p : LabelCode) (i : Label), label p (label (inverseCode p) i) = i := by
  decide +kernel

def labelEquiv (p : LabelCode) : Equiv.Perm Label where
  toFun := label p
  invFun := label (inverseCode p)
  left_inv := label_left_inverse p
  right_inv := label_right_inverse p

def lowAxis (i : Label) (second : Bool) : Axis :=
  if second then ![3, 4, 5] i else ![0, 1, 2] i

/-- The high axis opposite the omitted label: 0 ↦ 8, 1 ↦ 7, 2 ↦ 6. -/
def highAxis (omitted : Label) : Axis := ![8, 7, 6] omitted

/-- Push the original axes forward. The swap bits are indexed by old label. -/
def axisForward (p : LabelCode) (f : LowSwaps) : Axis → Axis :=
  ![lowAxis (label p 0) (f.getLsbD 0),
    lowAxis (label p 1) (f.getLsbD 1),
    lowAxis (label p 2) (f.getLsbD 2),
    lowAxis (label p 0) (!(f.getLsbD 0)),
    lowAxis (label p 1) (!(f.getLsbD 1)),
    lowAxis (label p 2) (!(f.getLsbD 2)),
    highAxis (label p 2), highAxis (label p 1), highAxis (label p 0)]

def axisBack (p : LabelCode) (f : LowSwaps) : Axis → Axis :=
  let r := label (inverseCode p)
  ![lowAxis (r 0) (f.getLsbD (r 0).val),
    lowAxis (r 1) (f.getLsbD (r 1).val),
    lowAxis (r 2) (f.getLsbD (r 2).val),
    lowAxis (r 0) (!(f.getLsbD (r 0).val)),
    lowAxis (r 1) (!(f.getLsbD (r 1).val)),
    lowAxis (r 2) (!(f.getLsbD (r 2).val)),
    highAxis (r 2), highAxis (r 1), highAxis (r 0)]

theorem axis_left_inverse : ∀ (p : LabelCode) (f : LowSwaps) (a : Axis),
    axisBack p f (axisForward p f a) = a := by
  decide +kernel

theorem axis_right_inverse : ∀ (p : LabelCode) (f : LowSwaps) (a : Axis),
    axisForward p f (axisBack p f a) = a := by
  decide +kernel

def axisEquiv (p : LabelCode) (f : LowSwaps) : Equiv.Perm Axis where
  toFun := axisForward p f
  invFun := axisBack p f
  left_inv := axis_left_inverse p f
  right_inv := axis_right_inverse p f

private abbrev cubeWord := D5.S3.Combinatorics.Graph.HypercubeCritical.cubeBitVec 9

def packBits (b : Axis → Bool) : Word := cubeWord.symm b

theorem packBits_get (b : Axis → Bool) (a : Axis) :
    (packBits b).getLsbD a.val = b a :=
  congrFun (cubeWord.apply_symm_apply b) a

/-- A genuine coordinate permutation, implemented by pulling bits back. -/
def rename (p : LabelCode) (f : LowSwaps) (x : Word) : Word :=
  packBits fun a => x.getLsbD (axisBack p f a).val

theorem rename_get (p : LabelCode) (f : LowSwaps) (x : Word) (a : Axis) :
    (rename p f x).getLsbD a.val = x.getLsbD (axisBack p f a).val :=
  packBits_get _ a

theorem rename_xor (p : LabelCode) (f : LowSwaps) (x y : Word) :
    rename p f (x ^^^ y) = rename p f x ^^^ rename p f y := by
  have hh (a : Axis) :
      (rename p f (x ^^^ y)).getLsbD a.val =
        (rename p f x ^^^ rename p f y).getLsbD a.val := by
    rw [rename_get p f (x ^^^ y) a, BitVec.getLsbD_xor,
      BitVec.getLsbD_xor, rename_get p f x a, rename_get p f y a]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro k hk
  exact hh ⟨k, hk⟩

/-- Renaming carries each four-axis block to its relabeled block. -/
theorem rename_masks : ∀ (p : LabelCode) (f : LowSwaps) (i : Label),
    rename p f (masks i) = masks (label p i) := by
  decide +kernel

def chooseShore (s : Bool) (c : Centers) (i : Label) : Word :=
  if s then opposite c i else c i

theorem chooseShore_other (s : Bool) (c : Centers) (i : Label) :
    chooseShore (!s) c i = chooseShore s c i ^^^ masks i := by
  cases s <;> simp [chooseShore, opposite, BitVec.xor_assoc]

def raw (p : LabelCode) (f : LowSwaps) (s : Bool) (c : Centers) (j : Label) : Word :=
  rename p f (chooseShore s c (label (inverseCode p) j))

/-- Translate both shores by the image of the chosen shore's new label-zero center. -/
def normalize (p : LabelCode) (f : LowSwaps) (s : Bool) (c : Centers) : Centers :=
  fun j => raw p f s c j ^^^ raw p f s c 0

def normalizeOther (p : LabelCode) (f : LowSwaps) (s : Bool)
    (c : Centers) : Centers :=
  fun j => raw p f (!s) c j ^^^ raw p f s c 0

/-- Both shores use the same translation, and the required pairing is preserved. -/
theorem normalize_pairing (p : LabelCode) (f : LowSwaps) (s : Bool)
    (c : Centers) (j : Label) :
    normalizeOther p f s c j = normalize p f s c j ^^^ masks j := by
  simp only [normalizeOther, normalize, raw, chooseShore_other, rename_xor,
    rename_masks, label_right_inverse]
  rw [BitVec.xor_assoc, BitVec.xor_comm (masks j), ← BitVec.xor_assoc]

/- Explicit 6-low/3-high splitting; each closed table below has only 512 inputs. -/

def low (x : Word) : BitVec 6 := x.setWidth 6
def high (x : Word) : BitVec 3 := (x >>> 6).setWidth 3
def join (l : BitVec 6) (h : BitVec 3) : Word := h ++ l

theorem join_split : ∀ x : Word, join (low x) (high x) = x := by
  decide +kernel

def differences01 : List Word :=
  [36, 39, 46, 53, 60, 63, 166, 180, 183, 190,
   293, 300, 303, 317, 420, 423, 430, 437, 444, 447]

def differences02 : List Word :=
  [18, 23, 30, 51, 58, 63, 86, 114, 119, 126,
   275, 282, 287, 315, 338, 343, 350, 371, 378, 383]

theorem split_difference01 : ∀ (l : BitVec 6) (h : BitVec 3),
    DeltaSix 0 1 (join l h) ↔ join l h ∈ differences01 := by
  decide +kernel

theorem split_difference02 : ∀ (l : BitVec 6) (h : BitVec 3),
    DeltaSix 0 2 (join l h) ↔ join l h ∈ differences02 := by
  decide +kernel

theorem mem_difference01 {x : Word} (h : DeltaSix 0 1 x) : x ∈ differences01 := by
  have hh : DeltaSix 0 1 x ↔ x ∈ differences01 := by
    simpa only [join_split] using split_difference01 (low x) (high x)
  exact hh.mp h

theorem mem_difference02 {x : Word} (h : DeltaSix 0 2 x) : x ∈ differences02 := by
  have hh : DeltaSix 0 2 x ↔ x ∈ differences02 := by
    simpa only [join_split] using split_difference02 (low x) (high x)
  exact hh.mp h

def placements : List (Word × Word) :=
  [(39, 30), (39, 58), (46, 23), (46, 51), (53, 30), (53, 58), (60, 23), (60, 51),
   (63, 86), (63, 114), (166, 63), (180, 63), (183, 126), (190, 119),
   (293, 282), (300, 275), (303, 338), (317, 338), (420, 287), (420, 315),
   (423, 350), (423, 378), (430, 343), (430, 371), (437, 350), (437, 378),
   (444, 343), (444, 371)]

/-- The 20-by-20 check uses the remaining two directed distance equations. -/
theorem placement_cover_check :
    (differences01.all fun x => differences02.all fun y =>
      decide (DeltaSix 1 2 (x ^^^ y) → (x, y) ∈ placements)) = true := by
  decide +kernel

theorem mem_placements {x y : Word} (hx : x ∈ differences01)
    (hy : y ∈ differences02) (hxy : DeltaSix 1 2 (x ^^^ y)) :
    (x, y) ∈ placements := by
  have hh := List.all_eq_true.mp placement_cover_check x hx
  exact (of_decide_eq_true (List.all_eq_true.mp hh y hy)) hxy

structure Certificate where
  perm : LabelCode
  swaps : LowSwaps
  shore : Bool
  mixed : Bool

/-- Proposed witnesses. Their truth and the table's coverage are checked separately. -/
def certificate (x y : Word) : Certificate :=
  match x.toNat, y.toNat with
  | 39, 30 => ⟨0, 0, false, false⟩
  | 39, 58 => ⟨0, 4, false, false⟩
  | 46, 23 => ⟨0, 1, false, false⟩
  | 46, 51 => ⟨0, 5, false, false⟩
  | 53, 30 => ⟨0, 2, false, false⟩
  | 53, 58 => ⟨0, 6, false, false⟩
  | 60, 23 => ⟨0, 3, false, false⟩
  | 60, 51 => ⟨0, 7, false, false⟩
  | 63, 86 => ⟨0, 0, false, true⟩
  | 63, 114 => ⟨0, 4, false, true⟩
  | 166, 63 => ⟨1, 0, false, true⟩
  | 180, 63 => ⟨1, 2, false, true⟩
  | 183, 126 => ⟨4, 1, true, true⟩
  | 190, 119 => ⟨4, 0, true, true⟩
  | 293, 282 => ⟨4, 0, false, true⟩
  | 300, 275 => ⟨4, 1, false, true⟩
  | 303, 338 => ⟨1, 2, true, true⟩
  | 317, 338 => ⟨1, 0, true, true⟩
  | 420, 287 => ⟨0, 4, true, true⟩
  | 420, 315 => ⟨0, 0, true, true⟩
  | 423, 350 => ⟨0, 7, true, false⟩
  | 423, 378 => ⟨0, 3, true, false⟩
  | 430, 343 => ⟨0, 6, true, false⟩
  | 430, 371 => ⟨0, 2, true, false⟩
  | 437, 350 => ⟨0, 5, true, false⟩
  | 437, 378 => ⟨0, 1, true, false⟩
  | 444, 343 => ⟨0, 4, true, false⟩
  | 444, 371 => ⟨0, 0, true, false⟩
  | _, _ => ⟨0, 0, false, false⟩

def Certified (x y : Word) : Prop :=
  let w := certificate x y
  ∀ j : Label,
    normalize w.perm w.swaps w.shore (triple x y) j = representative w.mixed j

instance (x y : Word) : Decidable (Certified x y) := by
  unfold Certified
  infer_instance

/-- Only the 28 explicit action witnesses are evaluated, with no existential search. -/
theorem action_check :
    (placements.all fun t => decide (Certified t.1 t.2)) = true := by
  decide +kernel

theorem normalization_of_placement {x y : Word} (h : (x, y) ∈ placements) :
    ∃ (p : LabelCode) (f : LowSwaps) (s mixed : Bool),
      normalize p f s (triple x y) = representative mixed := by
  have hh : Certified x y :=
    of_decide_eq_true (List.all_eq_true.mp action_check (x, y) h)
  exact ⟨(certificate x y).perm, (certificate x y).swaps,
    (certificate x y).shore, (certificate x y).mixed, funext hh⟩

/-- The requested group-action reduction, with canonical reanchoring explicit. -/
theorem exists_normalization (c : Centers) (hzero : c 0 = 0) (h : OppositeSix c) :
    ∃ (p : LabelCode) (f : LowSwaps) (s mixed : Bool),
      normalize p f s c = representative mixed := by
  have h01 : DeltaSix 0 1 (c 1) := by
    have hh := deltaSix_of_oppositeSix h (i := 0) (j := 1) (by decide)
    rw [hzero] at hh
    change DeltaSix 0 1 (0#9 ^^^ c 1) at hh
    rw [BitVec.zero_xor] at hh
    exact hh
  have h02 : DeltaSix 0 2 (c 2) := by
    have hh := deltaSix_of_oppositeSix h (i := 0) (j := 2) (by decide)
    rw [hzero] at hh
    change DeltaSix 0 2 (0#9 ^^^ c 2) at hh
    rw [BitVec.zero_xor] at hh
    exact hh
  have h12 : DeltaSix 1 2 (c 1 ^^^ c 2) :=
    deltaSix_of_oppositeSix h (by decide)
  have ht := mem_placements (mem_difference01 h01) (mem_difference02 h02) h12
  obtain ⟨p, f, s, mixed, hn⟩ := normalization_of_placement ht
  have hc : triple (c 1) (c 2) = c := by
    funext i
    fin_cases i <;> simp [triple, hzero]
  rw [hc] at hn
  exact ⟨p, f, s, mixed, hn⟩

/-- In particular the other shore is the paired representative, with the same axes. -/
theorem exists_paired_normalization (c : Centers) (hzero : c 0 = 0)
    (h : OppositeSix c) :
    ∃ (p : LabelCode) (f : LowSwaps) (s mixed : Bool),
      normalize p f s c = representative mixed ∧
      normalizeOther p f s c = opposite (representative mixed) := by
  obtain ⟨p, f, s, mixed, hn⟩ := exists_normalization c hzero h
  refine ⟨p, f, s, mixed, hn, ?_⟩
  funext j
  rw [normalize_pairing, hn]
  rfl


noncomputable section

open Finset
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves
open BalancedCriticalSpectrum (Q flip)
open Q9IsotropicHuang (parity)
open Q9SharedContactNormalized (LocalRules)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TightDistanceTwoNormalized (normalize_minimumDisplacements parity_normalize)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec cubeBitVec_xor_single)


open private normalize_hammingDist normalize_local_rules from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactNormalized
open private normalize_flip_axis from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoNormalized
open private differingAxes mem_minimumDisplacements from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

abbrev q := cubeBitVec 9

def single (a : Axis) : Word := BitVec.ofNat 9 (2 ^ a.val)

private theorem flip_word (x : Word) (a : Axis) : flip (q x) a = q (x ^^^ single a) :=
  (cubeBitVec_xor_single x a).symm

def wordAxes (w : Word) : Finset Axis :=
  univ.filter fun a => w.getLsbD a.val = true

/-- The exact eighteen masks, represented as axis sets rather than integers. -/
def family : Finset (Finset Axis) := Q9ThreePairedStars.contactMasks.toFinset.image wordAxes

lemma wordAxes_xor (x y : Word) :
    wordAxes (x ^^^ y) = differingAxes (q x) (q y) := by
  ext a
  simp only [wordAxes, differingAxes, mem_filter, mem_univ, true_and,
    BitVec.getLsbD_xor]
  change ((x.getLsbD a.val ^^ y.getLsbD a.val) = true) ↔
    x.getLsbD a.val ≠ y.getLsbD a.val
  cases x.getLsbD a.val <;> cases y.getLsbD a.val <;> decide

/-- An exact conversion, with no additional masks introduced by encoding. -/
lemma wordAxes_mem_family : ∀ w : Word,
    wordAxes w ∈ family ↔ w ∈ Q9ThreePairedStars.contactMasks := by
  decide +kernel

open private parity_eq_of_distance_two minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter

/-- Raw unsigned data needed from the actual three paired stars. Both shores
are recorded because the orbit normalization is allowed to exchange them. -/
structure RawGeometry (C D : Finset (Q 9))
    (z w : Label → Q 9) (b : Bool) : Prop where
  leftRules : LocalRules C
  rightRules : LocalRules D
  leftLeaves : ∀ i a, a ∈ coreAxes i → flip (z i) a ∈ C
  rightLeaves : ∀ i a, a ∈ coreAxes i → flip (w i) a ∈ D
  leftExterior : ∀ i, z i ∉ C
  rightExterior : ∀ i, w i ∉ D
  separation : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y
  exactMasks : minimumDisplacements C D b 2 = family

lemma RawGeometry.swap {C D : Finset (Q 9)} {z w : Label → Q 9} {b : Bool}
    (h : RawGeometry C D z w b) : RawGeometry D C w z b := by
  refine ⟨h.rightRules, h.leftRules, h.rightLeaves, h.leftLeaves,
    h.rightExterior, h.leftExterior, ?_, ?_⟩
  · intro x hx y hy
    simpa only [hammingDist_comm] using h.separation y hy x hx
  · rw [minimumDisplacements_swap_two, h.exactMasks]

lemma coreLeaves_membership (k : Fin 2) (s : Bool) (x : Word) :
    x ∈ Q9ThreePairedStars.coreLeaves k s ↔ ∃ (i : Label) (a : Axis), a ∈ coreAxes i ∧
      (Q9ThreePairedStars.centers k i ^^^ (if s then centerMask i else 0)) ^^^ single a = x := by
  simp [Q9ThreePairedStars.coreLeaves, List.mem_flatMap, List.mem_map, single]

lemma coreLeaves_odd (k : Fin 2) (s : Bool) {x : Word}
    (hx : x ∈ Q9ThreePairedStars.coreLeaves k s) : parity (q x) = true := by
  have h : ∀ (r : Fin 2) (t : Bool),
      ((Q9ThreePairedStars.coreLeaves r t).all fun x => decide (parity (q x) = true)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h k s) x hx)

/-- The reusable support-level affine transport. Here σ reads old coordinates,
so old axis a is pushed to σ.symm a; ρ pushes old cell labels to new ones. -/
theorem geometry_of_affine
    {C D : Finset (Q 9)} {z w : Label → Q 9} {b : Bool}
    (h : RawGeometry C D z w b)
    (σ : Equiv.Perm Axis) (ρ : Equiv.Perm Label) (o : Q 9) (k : Fin 2)
    (haxes : ∀ i a, a ∈ coreAxes i ↔ σ.symm a ∈ coreAxes (ρ i))
    (hfamily : family.map (mapEmbedding σ.symm.toEmbedding).toEmbedding = family)
    (hshift : b + parity o = true)
    (hz : ∀ i, CubeCoordinateNormalization.normalize σ o (z i) = q (Q9ThreePairedStars.centers k (ρ i)))
    (hw : ∀ i, CubeCoordinateNormalization.normalize σ o (w i) =
      q (Q9ThreePairedStars.centers k (ρ i) ^^^ centerMask (ρ i))) :
    Q9ThreePairedStars.Geometry (C.map (CubeCoordinateNormalization.normalize σ o).toEmbedding)
      (D.map (CubeCoordinateNormalization.normalize σ o).toEmbedding) k := by
  classical
  let e := CubeCoordinateNormalization.normalize σ o
  let A := C.map e.toEmbedding
  let B := D.map e.toEmbedding
  have hmasks : minimumDisplacements A B true 2 = family := by
    change minimumDisplacements (C.map (CubeCoordinateNormalization.normalize σ o).toEmbedding)
      (D.map (CubeCoordinateNormalization.normalize σ o).toEmbedding) true 2 = family
    rw [← hshift, normalize_minimumDisplacements, h.exactMasks, hfamily]
  have hcore (j : Label) (a : Axis) (ha : a ∈ coreAxes j) :
      σ a ∈ coreAxes (ρ.symm j) := by
    apply (haxes (ρ.symm j) (σ a)).mpr
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using ha
  refine ⟨normalize_local_rules σ o C h.leftRules, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, a, ha, he⟩ := (coreLeaves_membership k false x).mp hx
    simp only [Bool.false_eq_true, ite_false] at he
    change (Q9ThreePairedStars.centers k j ^^^ 0#9) ^^^ single a = x at he
    rw [BitVec.xor_zero] at he
    have hu := h.leftLeaves (ρ.symm j) (σ a) (hcore j a ha)
    have hv : e (flip (z (ρ.symm j)) (σ a)) ∈ A :=
      mem_map.mpr ⟨_, hu, rfl⟩
    change CubeCoordinateNormalization.normalize σ o (flip (z (ρ.symm j)) (σ a)) ∈ A at hv
    rw [normalize_flip_axis, hz, Equiv.apply_symm_apply,
      flip_word, he] at hv
    exact hv
  · intro y hy
    obtain ⟨j, a, ha, he⟩ := (coreLeaves_membership k true y).mp hy
    simp only [ite_true] at he
    have hu := h.rightLeaves (ρ.symm j) (σ a) (hcore j a ha)
    have hv : e (flip (w (ρ.symm j)) (σ a)) ∈ B :=
      mem_map.mpr ⟨_, hu, rfl⟩
    change CubeCoordinateNormalization.normalize σ o (flip (w (ρ.symm j)) (σ a)) ∈ B at hv
    rw [normalize_flip_axis, hw, Equiv.apply_symm_apply,
      flip_word, he] at hv
    exact hv
  · intro j hj
    have hj' : e (z (ρ.symm j)) ∈ A := by
      simpa only [e, hz, Equiv.apply_symm_apply] using hj
    have hi : z (ρ.symm j) ∈ C := by
      simpa only [A, mem_map_equiv, Equiv.symm_apply_apply] using hj'
    exact h.leftExterior (ρ.symm j) hi
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    change 2 ≤ hammingDist (e u) (e v)
    change 2 ≤ hammingDist (CubeCoordinateNormalization.normalize σ o u)
      (CubeCoordinateNormalization.normalize σ o v)
    rw [normalize_hammingDist]
    exact h.separation u hu v hv
  · intro x y hx hy hyl hd
    have hyp : parity (q y) = true := coreLeaves_odd k true hyl
    have hxp : parity (q x) = true := (parity_eq_of_distance_two hd).trans hyp
    have hm : differingAxes (q x) (q y) ∈ minimumDisplacements A B true 2 :=
      mem_minimumDisplacements.mpr ⟨q x, hx, q y, hy, hxp, hd, rfl⟩
    rw [hmasks, ← wordAxes_xor] at hm
    exact (wordAxes_mem_family (x ^^^ y)).mp hm

/-- Finite structural checks for all 48 row-graph coordinate automorphisms.
These do not claim that either actual component is fixed by an automorphism. -/
lemma row_axis_action : ∀ (p : LabelCode) (f : LowSwaps) (i : Label) (a : Axis),
    a ∈ coreAxes i ↔ axisEquiv p f a ∈ coreAxes (labelEquiv p i) := by
  decide +kernel

lemma row_family_action : ∀ (p : LabelCode) (f : LowSwaps),
    family.map (mapEmbedding (axisEquiv p f).toEmbedding).toEmbedding = family := by
  decide +kernel

/-- The cube-affine map is exactly the bit-word renaming, with one common
old-coordinate origin. The orbit draft writes the same map as R(x) XOR R(o). -/
lemma normalize_word (p : LabelCode) (f : LowSwaps) (o x : Word) :
    CubeCoordinateNormalization.normalize (axisEquiv p f).symm (q o) (q x) =
      q (rename p f (x ^^^ o)) := by
  funext a
  change (x.getLsbD (axisBack p f a).val != o.getLsbD (axisBack p f a).val) =
    (rename p f (x ^^^ o)).getLsbD a.val
  rw [rename_get, BitVec.getLsbD_xor]

/-- Once an orbit witness maps both actual center triples, no extra local
geometric conditions are needed to invoke the published Boolean exclusion. -/
theorem no_affine_three_paired_stars
    {C D : Finset (Q 9)} {z w : Label → Q 9} {b : Bool}
    (h : RawGeometry C D z w b)
    (p : LabelCode) (f : LowSwaps) (o : Q 9) (k : Fin 2)
    (horigin : parity o = !b)
    (hz : ∀ i, CubeCoordinateNormalization.normalize (axisEquiv p f).symm o (z i) =
      q (Q9ThreePairedStars.centers k (labelEquiv p i)))
    (hw : ∀ i, CubeCoordinateNormalization.normalize (axisEquiv p f).symm o (w i) =
      q (Q9ThreePairedStars.centers k (labelEquiv p i) ^^^ centerMask (labelEquiv p i))) : False := by
  have hshift : b + parity o = true := by rw [horigin]; cases b <;> rfl
  apply Q9ThreePairedStars.no_three_paired_stars k
  exact geometry_of_affine h (axisEquiv p f).symm (labelEquiv p) o k
    (row_axis_action p f) (row_family_action p f) hshift hz hw


private def relative (c : Centers) : Centers := fun i => c i ^^^ c 0

private theorem xor_common (x y t : Word) :
    (x ^^^ t) ^^^ (y ^^^ t) = x ^^^ y := by
  calc
    _ = (x ^^^ y) ^^^ (t ^^^ t) := by ac_rfl
    _ = _ := by simp

private theorem chooseShore_relative (s : Bool) (c : Centers) (i : Label) :
    chooseShore s (relative c) i = chooseShore s c i ^^^ c 0 := by
  cases s
  · rfl
  · simp only [chooseShore, ite_true, opposite, relative]
    ac_rfl

private theorem relative_oppositeSix {c : Centers} (h : OppositeSix c) :
    OppositeSix (relative c) := by
  intro i j hij
  have hp := chooseShore_relative true c j
  change opposite (relative c) j = opposite c j ^^^ c 0 at hp
  change weight ((c i ^^^ c 0) ^^^ opposite (relative c) j) = 6
  rw [hp, xor_common]
  exact h i j hij

private theorem affine_at_label (p : LabelCode) (f : LowSwaps) (s t : Bool)
    (c : Centers) (i : Label) :
    CubeCoordinateNormalization.normalize (axisEquiv p f).symm
        (q (chooseShore s c (label (inverseCode p) 0))) (q (chooseShore t c i)) =
      q (raw p f t (relative c) (label p i) ^^^ raw p f s (relative c) 0) := by
  rw [normalize_word]
  simp only [raw, label_left_inverse, chooseShore_relative, ← rename_xor, xor_common]

private theorem representative_eq (mixed : Bool) :
    representative mixed = Q9ThreePairedStars.centers (if mixed then 1 else 0) := by
  cases mixed <;> rfl

/-- The existence of three opposing stars with the row 2370 mask family,
common center parity and six off-label cross distances equal to six. -/
def claim : Prop :=
  ∃ (C D : Finset (Q 9)) (c : Centers) (b : Bool),
    RawGeometry C D (fun i => q (c i)) (fun i => q (opposite c i)) b ∧
    (∀ i, parity (q (c i)) = !b ∧ parity (q (opposite c i)) = !b) ∧
    OppositeSix c

/-- The three paired stars are impossible in arbitrary original coordinates. -/
theorem no_three_stars_of_cross_distance_six : ¬ claim := by
  rintro ⟨C, D, c, b, h, hp, hd⟩
  obtain ⟨p, f, s, mixed, hn, ho⟩ := exists_paired_normalization (relative c)
    (show relative c 0 = 0 by simp [relative]) (relative_oppositeSix hd)
  let k : Fin 2 := if mixed then 1 else 0
  let o := q (chooseShore s c (label (inverseCode p) 0))
  have hp' : parity o = !b := by
    cases s
    · exact (hp (label (inverseCode p) 0)).1
    · exact (hp (label (inverseCode p) 0)).2
  have hz (i : Label) :
      CubeCoordinateNormalization.normalize (axisEquiv p f).symm o (q (chooseShore s c i)) =
        q (Q9ThreePairedStars.centers k (labelEquiv p i)) := by
    rw [affine_at_label]
    change q (normalize p f s (relative c) (label p i)) =
      q (Q9ThreePairedStars.centers k (label p i))
    rw [hn, representative_eq]
  have hw (i : Label) :
      CubeCoordinateNormalization.normalize (axisEquiv p f).symm o (q (chooseShore (!s) c i)) =
        q (Q9ThreePairedStars.centers k (labelEquiv p i) ^^^ centerMask (labelEquiv p i)) := by
    rw [affine_at_label]
    change q (normalizeOther p f s (relative c) (label p i)) =
      q (Q9ThreePairedStars.centers k (label p i) ^^^ centerMask (label p i))
    rw [ho, opposite, representative_eq]
  cases s
  · exact no_affine_three_paired_stars h p f o k hp' hz hw
  · exact no_affine_three_paired_stars h.swap p f o k hp' hz hw

#print axioms no_three_stars_of_cross_distance_six

end

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.OpposingStars.Q9PairedStarAction
