/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/InverseFrameReturn
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact inverse-route collision rates calibrate independent frame redraws and slip. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.NativeRotations
import Mathlib.Analysis.Real.Sqrt

open Matrix
open scoped Matrix

set_option autoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn

open D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.NativeRotations
  (integerRepresentative)

open D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame
  (Reference rotation column rowSign signed_axis_references)

abbrev Frame := Matrix (Fin 3) (Fin 3) ℤ

private def positiveQuarter (axis : Fin 3) : Frame :=
  ![!![1,0,0; 0,0,-1; 0,1,0],
    !![0,0,1; 0,1,0; -1,0,0],
    !![0,-1,0; 1,0,0; 0,0,1]] axis

abbrev Slip := Fin 3 × Bool

def slipFrame (s : Slip) : Frame :=
  if s.2 then (positiveQuarter s.1)ᵀ else positiveQuarter s.1

def sampledFrame (s : Option Slip) : Frame := s.elim 1 slipFrame

def outward (R U : Frame) : Frame := Uᵀ * R * U

private theorem sampled_orthogonal :
    ∀ s : Option Slip, (sampledFrame s)ᵀ * sampledFrame s = 1 := by decide +kernel

private theorem outward_orthogonal (R U : Frame) (r : Rᵀ * R = 1) (u : Uᵀ * U = 1) :
    (outward R U)ᵀ * outward R U = 1 := by
  have hu' := mul_eq_one_comm.mp u
  simp only [outward, transpose_mul, transpose_transpose, mul_assoc]
  rw [← mul_assoc U Uᵀ (R * U), hu', one_mul, ← mul_assoc Rᵀ R U, r, one_mul, u]

theorem observed_inverse_product (r : Reference) (s t : Option Slip) :
    outward (rotation r) (sampledFrame s) * outward ((rotation r)ᵀ) (sampledFrame t) = 1 ↔
      outward (rotation r) (sampledFrame s) = outward (rotation r) (sampledFrame t) := by
  let A := outward (rotation r) (sampledFrame s)
  let B := outward (rotation r) (sampledFrame t)
  have hB : Bᵀ * B = 1 :=
    outward_orthogonal _ _ (signed_axis_references.1 r).1 (sampled_orthogonal t)
  have trans : outward (rotation r)ᵀ (sampledFrame t) = Bᵀ := by
    simp [B, outward, transpose_mul, transpose_transpose, mul_assoc]
  change A * outward (rotation r)ᵀ (sampledFrame t) = 1 ↔ A = B
  rw [trans]
  constructor
  · intro h
    have hb := congrArg (fun X : Frame => X * B) h
    simpa [mul_assoc, hB] using hb
  · intro same
    rw [same]
    exact mul_eq_one_comm.mp hB

inductive Turn where
  | identity | axisHalf | quarter | third | edgeHalf
  deriving DecidableEq, Repr

private def frameClass (R : Frame) : Turn :=
  if R.trace = 3 then .identity
  else if R.trace = 1 then .quarter
  else if R.trace = 0 then .third
  else if decide (R = Matrix.diagonal fun i => R i i) then .axisHalf
  else .edgeHalf

def turnClass (r : Reference) : Turn := frameClass (rotation r)

def fixedSlips (R : Frame) : ℕ :=
  (Finset.univ.filter (fun s : Slip => outward R (slipFrame s) = R)).card

def equalSlipPairs (R : Frame) : ℕ :=
  (Finset.univ.filter (fun ab : Slip × Slip =>
    outward R (slipFrame ab.1) = outward R (slipFrame ab.2))).card

def exactCounts : Turn → ℕ × ℕ
  | .identity => (6,36)
  | .axisHalf => (2,12)
  | .quarter => (2,8)
  | .third => (0,12)
  | .edgeHalf => (0,8)

private def axisPullback (r : Reference) : Fin 3 ≃ Fin 3 where
  toFun := column r.1 r.2.1
  invFun := fun a => if r.1 then r.2.1 - a else a - r.2.1
  left_inv := by
    intro a
    change (if r.1 then r.2.1 - column r.1 r.2.1 a else column r.1 r.2.1 a - r.2.1) = a
    cases r with
    | mk odd panel => cases odd <;> simp [column, sub_sub_cancel, add_sub_cancel_left]
  right_inv := by
    intro a
    change column r.1 r.2.1 (if r.1 then r.2.1 - a else a - r.2.1) = a
    cases r with
    | mk odd panel => cases odd <;> simp [column, sub_sub_cancel, add_sub_cancel]

private def negativeRow (r : Reference) (a : Fin 3) : Bool := decide (rowSign r.1 r.2.2 a = -1)

private def slipPermutation (r : Reference) : Slip ≃ Slip where
  toFun s := ((axisPullback r).symm s.1, Bool.xor (negativeRow r ((axisPullback r).symm s.1)) s.2)
  invFun s := (axisPullback r s.1, Bool.xor (negativeRow r s.1) s.2)
  left_inv := by
    rintro ⟨a, b⟩
    change (axisPullback r ((axisPullback r).symm a), Bool.xor
      (negativeRow r ((axisPullback r).symm a)) (Bool.xor (negativeRow r ((axisPullback r).symm a)) b)) = (a, b)
    simp
  right_inv := by
    rintro ⟨a, b⟩
    change ((axisPullback r).symm (axisPullback r a), Bool.xor
      (negativeRow r ((axisPullback r).symm (axisPullback r a))) (Bool.xor (negativeRow r a) b)) = (a, b)
    simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem conjugate_slip (r : Reference) (s : Slip) :
    slipFrame (slipPermutation r s) = rotation r * slipFrame s * (rotation r)ᵀ := by
  rcases r with ⟨odd, shift, a, b⟩
  rcases s with ⟨axis, clockwise⟩
  ext i j
  cases odd <;> fin_cases shift <;> cases a <;> cases b <;>
    fin_cases axis <;> cases clockwise <;> fin_cases i <;> fin_cases j <;> decide +kernel

private def conjugateFrame (r : Reference) (R : Frame) : Frame :=
  rotation r * R * (rotation r)ᵀ

private theorem conjugateFrame_injective (r : Reference) : Function.Injective (conjugateFrame r) := by
  intro R T equals
  have orthogonal := (signed_axis_references.1 r).1
  have both := congrArg (fun D : Frame => (rotation r)ᵀ * D * rotation r) equals
  simpa [conjugateFrame, ← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation r)ᵀ (rotation r),
    orthogonal] using both

private theorem conjugate_outward (r : Reference) (R : Frame) (s : Slip) :
    outward (conjugateFrame r R) (slipFrame (slipPermutation r s)) =
      conjugateFrame r (outward R (slipFrame s)) := by
  have orthogonal := (signed_axis_references.1 r).1
  rw [conjugate_slip]
  simp only [outward, conjugateFrame, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (rotation r)ᵀ (rotation r), orthogonal, one_mul]

private theorem filter_card_equiv {A : Type} [Fintype A] (e : A ≃ A)
    (p q : A → Prop) [DecidablePred p] [DecidablePred q] (iff : ∀ a, q (e a) ↔ p a) :
    (Finset.univ.filter q).card = (Finset.univ.filter p).card := by
  symm
  refine Finset.card_bij' (fun a _ => e a) (fun a _ => e.symm a) ?_ ?_
    (fun a _ => e.symm_apply_apply a) (fun a _ => e.apply_symm_apply a)
  · intro a ha
    simpa [iff a] using ha
  · intro a ha
    have equivalent := iff (e.symm a)
    simpa [← equivalent] using ha

private theorem counts_conjugate (r : Reference) (R : Frame) :
    (fixedSlips (conjugateFrame r R), equalSlipPairs (conjugateFrame r R)) =
      (fixedSlips R, equalSlipPairs R) := by
  congr 1
  · unfold fixedSlips
    apply filter_card_equiv (slipPermutation r)
    intro s
    rw [conjugate_outward]
    exact (conjugateFrame_injective r).eq_iff
  · unfold equalSlipPairs
    apply filter_card_equiv ((slipPermutation r).prodCongr (slipPermutation r))
    intro s
    change outward (conjugateFrame r R) (slipFrame (slipPermutation r s.1)) =
      outward (conjugateFrame r R) (slipFrame (slipPermutation r s.2)) ↔ _
    rw [conjugate_outward, conjugate_outward]
    exact (conjugateFrame_injective r).eq_iff


private def pairCount (p : Slip × Slip → Prop) [DecidablePred p] : ℕ :=
  (Finset.univ.filter p).card

private theorem pair_count_same_axis : pairCount (fun ab => ab.1.1 = ab.2.1) = 12 := by
  let embed : Fin 3 × Bool × Bool ↪ Slip × Slip :=
    ⟨fun s => ((s.1, s.2.1), (s.1, s.2.2)), by
      rintro ⟨a,b,c⟩ ⟨d,e,f⟩ equ
      simp at equ
      simp [equ.1, equ.2.2]⟩
  have filtered : Finset.univ.filter (fun ab : Slip × Slip => ab.1.1 = ab.2.1) =
      Finset.univ.map embed := by
    ext ab
    rcases ab with ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl
      exact ⟨(a,b,d), rfl⟩
    · rintro ⟨⟨i,e,f⟩, equ⟩
      change ((i,e),(i,f)) = ((a,b),(c,d)) at equ
      exact (congrArg (fun ab : Slip × Slip => ab.1.1) equ).symm.trans
        (congrArg (fun ab : Slip × Slip => ab.2.1) equ)
  rw [pairCount, filtered, Finset.card_map, Finset.card_univ]
  decide

private def diagonalSlips : Finset (Slip × Slip) :=
  Finset.univ.map ⟨fun s => (s,s), fun _ _ h => congrArg Prod.fst h⟩

private def oppositeSlips (i : Fin 3) : Finset (Slip × Slip) :=
  {((i,false),(i,true)), ((i,true),(i,false))}

private theorem pair_count_one_twin (i : Fin 3) :
    pairCount (fun ab => ab.1 = ab.2 ∨ (ab.1.1 = i ∧ ab.2.1 = i)) = 8 := by
  have diagMem (ab : Slip × Slip) : ab ∈ diagonalSlips ↔ ab.1 = ab.2 := by
    simp only [diagonalSlips, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      rfl
    · rintro equ
      refine ⟨ab.1, ?_⟩
      change (ab.1, ab.1) = ab
      exact Prod.ext rfl equ
  have offMem (ab : Slip × Slip) :
      ab ∈ oppositeSlips i ↔ ab.1 ≠ ab.2 ∧ ab.1.1 = i ∧ ab.2.1 = i := by
    rcases ab with ⟨⟨a,b⟩,⟨c,d⟩⟩
    cases b <;> cases d <;> simp [oppositeSlips, and_comm, and_assoc] <;> grind
  have disjoint : Disjoint diagonalSlips (oppositeSlips i) := by
    apply Finset.disjoint_left.mpr
    exact fun ab hdiag hoff => ((offMem ab).mp hoff).1 ((diagMem ab).mp hdiag)
  have filtered : Finset.univ.filter (fun ab : Slip × Slip => ab.1 = ab.2 ∨
      (ab.1.1 = i ∧ ab.2.1 = i)) = diagonalSlips ∪ oppositeSlips i := by
    ext ab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, diagMem, offMem]
    tauto
  have offCard : (oppositeSlips i).card = 2 := by
    simp [oppositeSlips]
  have diagCard : diagonalSlips.card = 6 := by
    simp [diagonalSlips, Fintype.card_prod]
  rw [pairCount, filtered, Finset.card_union_of_disjoint disjoint, diagCard, offCard]

private def thirdPermutation : Slip ≃ Slip where
  toFun s := (if s.2 then s.1 - 1 else s.1, s.2)
  invFun s := (if s.2 then s.1 + 1 else s.1, s.2)
  left_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp

private theorem pair_count_third :
    pairCount (fun ab => (thirdPermutation ab.1).1 = (thirdPermutation ab.2).1) = 12 := by
  refine (filter_card_equiv (thirdPermutation.prodCongr thirdPermutation) _
    (fun ab => ab.1.1 = ab.2.1) (fun _ => Iff.rfl)).symm.trans pair_count_same_axis


private def fixesRepresentative (k : Fin 5) (s : Slip) : Prop :=
  if k = 0 then True else if k = 1 ∨ k = 3 then s.1 = 0 else False

private def sameConjugate (k : Fin 5) (ab : Slip × Slip) : Prop :=
  if k = 0 then True
  else if k = 1 then ab.1.1 = ab.2.1
  else if k = 2 then ab.1 = ab.2 ∨ (ab.1.1 = 2 ∧ ab.2.1 = 2)
  else if k = 3 then ab.1 = ab.2 ∨ (ab.1.1 = 0 ∧ ab.2.1 = 0)
  else (thirdPermutation ab.1).1 = (thirdPermutation ab.2).1

private instance (k : Fin 5) (s : Slip) : Decidable (fixesRepresentative k s) := by
  unfold fixesRepresentative
  infer_instance

private instance (k : Fin 5) (ab : Slip × Slip) : Decidable (sameConjugate k ab) := by
  unfold sameConjugate
  infer_instance

set_option maxRecDepth 30000 in
private theorem representative_fixed (k : Fin 5) (s : Slip) :
    outward (integerRepresentative k) (slipFrame s) = integerRepresentative k ↔ fixesRepresentative k s := by
  rcases s with ⟨a,b⟩
  fin_cases k <;> fin_cases a <;> cases b <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem representative_collisions (k : Fin 5) (a b : Slip) :
    outward (integerRepresentative k) (slipFrame a) = outward (integerRepresentative k) (slipFrame b) ↔
      sameConjugate k (a,b) := by
  rcases a with ⟨a,s⟩
  rcases b with ⟨b,t⟩
  fin_cases k <;> fin_cases a <;> fin_cases b <;> cases s <;> cases t <;> decide +kernel

private theorem slips_on_axis (i : Fin 3) :
    (Finset.univ.filter (fun s : Slip => s.1 = i)).card = 2 := by
  let embed : Bool ↪ Slip := ⟨fun b => (i,b), fun a b eq => congrArg Prod.snd eq⟩
  have filtered : Finset.univ.filter (fun s : Slip => s.1 = i) = Finset.univ.map embed := by
    ext s
    rcases s with ⟨j,b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro rfl
      exact ⟨b, rfl⟩
    · rintro ⟨a, eq⟩
      exact (congrArg Prod.fst eq).symm
  rw [filtered, Finset.card_map, Finset.card_univ]
  rfl

private def shape (k : Fin 5) : Turn := ![.identity,.axisHalf,.edgeHalf,.quarter,.third] k

private theorem representative_counts (k : Fin 5) :
    (fixedSlips (integerRepresentative k), equalSlipPairs (integerRepresentative k)) = exactCounts (shape k) := by
  have fixed : Finset.univ.filter (fun s : Slip => outward (integerRepresentative k) (slipFrame s) =
      integerRepresentative k) = Finset.univ.filter (fixesRepresentative k) :=
    Finset.filter_congr (fun s _ => representative_fixed k s)
  have equal : Finset.univ.filter (fun ab : Slip × Slip =>
        outward (integerRepresentative k) (slipFrame ab.1) = outward (integerRepresentative k) (slipFrame ab.2)) =
      Finset.univ.filter (sameConjugate k) :=
    Finset.filter_congr (fun ab _ => representative_collisions k ab.1 ab.2)
  rw [fixedSlips, equalSlipPairs, fixed, equal]
  change ((Finset.univ.filter (fixesRepresentative k)).card,
    pairCount (sameConjugate k)) = exactCounts (shape k)
  fin_cases k
  · apply Prod.ext
    · change (Finset.univ.filter (fun _ : Slip => True)).card = 6
      simp [Fintype.card_prod]
    · change (Finset.univ.filter (fun _ : Slip × Slip => True)).card = 36
      simp [Fintype.card_prod]
  · exact Prod.ext (slips_on_axis 0) pair_count_same_axis
  · refine Prod.ext ?_ (pair_count_one_twin 2)
    change (Finset.univ.filter (fun _ : Slip => False)).card = 0
    simp
  · exact Prod.ext (slips_on_axis 0) (pair_count_one_twin 0)
  · refine Prod.ext ?_ pair_count_third
    change (Finset.univ.filter (fun _ : Slip => False)).card = 0
    simp


private theorem conjugation_entries (r : Reference) (A : Frame) (i j : Fin 3) :
    conjugateFrame r A i j =
      rowSign r.1 r.2.2 i * A ((axisPullback r) i) ((axisPullback r) j) * rowSign r.1 r.2.2 j := by
  have entry (i j : Fin 3) :
      rotation r i j = if j = (axisPullback r) i then rowSign r.1 r.2.2 i else 0 := rfl
  simp [conjugateFrame, Matrix.mul_apply, Matrix.transpose_apply, entry, Finset.sum_ite_eq',
    mul_ite, ite_mul, mul_zero, zero_mul]

private theorem rowSign_nonzero (r : Reference) (i : Fin 3) : rowSign r.1 r.2.2 i ≠ 0 := by
  rcases r with ⟨odd,shift,a,b⟩
  cases odd <;> cases a <;> cases b <;> fin_cases i <;>
    simp [rowSign, D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame.sign]

private def diagonalOnly (A : Frame) : Prop := ∀ i j, i ≠ j → A i j = 0

private theorem diagonal_iff (A : Frame) :
    diagonalOnly A ↔ A = Matrix.diagonal (fun i => A i i) := by
  constructor
  · intro h
    ext i j
    by_cases same : i = j
    · subst j
      simp
    · exact (h i j same).trans (Matrix.diagonal_apply_ne _ same).symm
  · intro h i j distinct
    rw [congrFun (congrFun h i) j]
    exact Matrix.diagonal_apply_ne _ distinct

private theorem diagonal_conjugation (r : Reference) (A : Frame) :
    diagonalOnly (conjugateFrame r A) ↔ diagonalOnly A := by
  constructor
  · intro after i j hne
    let axis := axisPullback r
    have orig := after (axis.symm i) (axis.symm j) (fun eq => hne (axis.symm.injective eq))
    rw [conjugation_entries] at orig
    simp only [axis, Equiv.apply_symm_apply] at orig
    exact ((mul_eq_zero.mp orig).resolve_right (rowSign_nonzero r _)
      |> mul_eq_zero.mp).resolve_left (rowSign_nonzero r _)
  · intro before i j hne
    rw [conjugation_entries, before _ _ (fun eq => hne ((axisPullback r).injective eq)), mul_zero, zero_mul]

private theorem frameClass_conjugation (r : Reference) (A : Frame) :
    frameClass (conjugateFrame r A) = frameClass A := by
  have trace : (conjugateFrame r A).trace = A.trace := by
    unfold conjugateFrame
    rw [Matrix.trace_mul_cycle, (signed_axis_references.1 r).1, one_mul]
  have diagonal : conjugateFrame r A = Matrix.diagonal (fun i => conjugateFrame r A i i) ↔
      A = Matrix.diagonal (fun i => A i i) :=
    (diagonal_iff _).symm.trans
      ((diagonal_conjugation r A).trans (diagonal_iff _))
  unfold frameClass
  simp only [trace, decide_eq_true_eq, diagonal]

theorem exact_frame_counts (r : Reference) :
    (fixedSlips (rotation r), equalSlipPairs (rotation r)) = exactCounts (turnClass r) := by
  obtain ⟨k,u,h⟩ :=
    D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.NativeRotations.every_cube_rotation_has_representative r
  have conj : rotation r = conjugateFrame u (integerRepresentative k) := h
  have kind : frameClass (integerRepresentative k) = shape k := by
    fin_cases k <;> decide +kernel
  change (fixedSlips (rotation r), equalSlipPairs (rotation r)) = exactCounts (frameClass (rotation r))
  rw [conj, counts_conjugate, frameClass_conjugation, kind]
  exact representative_counts k

noncomputable section

def weight (t : ℝ) : Option Slip → ℝ
  | none => 1-t
  | some _ => t/6

def independentReturn (R : Frame) (t : ℝ) : ℝ :=
  ∑ s : Option Slip, ∑ u : Option Slip,
    if outward R (sampledFrame s) = outward R (sampledFrame u) then weight t s * weight t u else 0

private theorem outward_identity (R : Frame) : outward R (1 : Frame) = R := by
  simp [outward]

private theorem sum_indicator {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (c : ℝ) :
    (∑ x : ι, if P x then c else 0) = ((Finset.univ.filter P).card : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem independent_return_by_counts (R : Frame) (t : ℝ) :
    independentReturn R t = (1-t)^2 +
      ((fixedSlips R : ℕ) : ℝ) * ((1-t)*(t/6) + (t/6)*(1-t)) +
      ((equalSlipPairs R : ℕ) : ℝ) * (t/6 * (t/6)) := by
  unfold independentReturn
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, sampledFrame, Option.elim_none, Option.elim_some,
    outward_identity, weight, eq_self, ite_true]
  rw [Finset.sum_add_distrib]
  have first :
      (∑ s : Slip, if R = outward R (slipFrame s) then (1-t)*(t/6) else 0) =
        (fixedSlips R : ℝ) * ((1-t)*(t/6)) := by
    simp only [eq_comm (a := R), sum_indicator, fixedSlips]
  have second :
      (∑ s : Slip, if outward R (slipFrame s) = R then (t/6)*(1-t) else 0) =
        (fixedSlips R : ℝ) * ((t/6)*(1-t)) := by
    exact sum_indicator _ _
  have both :
      (∑ s : Slip, ∑ u : Slip,
        if outward R (slipFrame s) = outward R (slipFrame u) then t/6*(t/6) else 0) =
        (equalSlipPairs R : ℝ) * (t/6*(t/6)) := by
    have split := Fintype.sum_prod_type (f := fun (pair : Slip × Slip) =>
      if outward R (slipFrame pair.1) = outward R (slipFrame pair.2) then t/6*(t/6) else 0)
    rw [← split]
    exact sum_indicator _ _
  calc
    _ = ((1-t)*(1-t) + (fixedSlips R : ℝ)*((1-t)*(t/6))) +
        ((fixedSlips R : ℝ)*((t/6)*(1-t)) + (equalSlipPairs R : ℝ)*(t/6*(t/6))) := by
      exact congrArg₂ (· + ·) (congrArg ((1-t)*(1-t) + ·) first) (congrArg₂ (· + ·) second both)
    _ = _ := by ring

def classReturn (t : ℝ) : Turn → ℝ
  | .identity => 1
  | .axisHalf => 1-4*t/3+2*t^2/3
  | .quarter => 1-4*t/3+5*t^2/9
  | .third => 1-2*t+4*t^2/3
  | .edgeHalf => 1-2*t+11*t^2/9

theorem native_return_formula (t : ℝ) (r : Reference) :
    independentReturn (rotation r) t = classReturn t (turnClass r) := by
  rw [independent_return_by_counts]
  have first := congrArg Prod.fst (exact_frame_counts r)
  have second := congrArg Prod.snd (exact_frame_counts r)
  change fixedSlips (rotation r) = (exactCounts (turnClass r)).1 at first
  change equalSlipPairs (rotation r) = (exactCounts (turnClass r)).2 at second
  rw [first, second]
  cases turnClass r <;> norm_num [exactCounts, classReturn] <;> ring

def mixedNonreturn (t α : ℝ) (kind : Turn) : ℝ := (1-α) * (1-classReturn t kind)

abbrev DrawPair := Option Slip × Option Slip

def recordedProduct (r : Reference) (draw : DrawPair) : Frame :=
  outward (rotation r) (sampledFrame draw.1) * outward (rotation r)ᵀ (sampledFrame draw.2)

private theorem weights_nonneg (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (s : Option Slip) :
    0 ≤ weight t s := by
  cases s
  · exact sub_nonneg.mpr hi
  · change 0 ≤ t / 6
    positivity

private theorem weights_sum (t : ℝ) : ∑ s, weight t s = 1 := by
  rw [Fintype.sum_option]
  simp [weight]
  ring

private theorem pair_weight_sum (t : ℝ) :
    (∑ d : DrawPair, weight t d.1 * weight t d.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, weights_sum, mul_one]

def eventMass (r : Reference) (t : ℝ) (E : Set Frame) : ℝ := by
  classical
  exact ∑ d : DrawPair, if recordedProduct r d ∈ E then weight t d.1 * weight t d.2 else 0

theorem identity_event_mass (r : Reference) (t : ℝ) :
    eventMass r t {1} = independentReturn (rotation r) t := by
  classical
  unfold eventMass independentReturn
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : outward (rotation r) (sampledFrame s) = outward (rotation r) (sampledFrame u)
  · have yes : recordedProduct r (s,u) = 1 := (observed_inverse_product r s u).2 h
    have mem : recordedProduct r (s,u) ∈ ({1} : Set Frame) := Set.mem_singleton_iff.mpr yes
    rw [ite_eq_left mem, ite_eq_left h]
  · have no : recordedProduct r (s,u) ≠ 1 := (observed_inverse_product r s u).not.mpr h
    have mem : recordedProduct r (s,u) ∉ ({1} : Set Frame) := no ∘ Set.mem_singleton_iff.mp
    rw [ite_eq_right mem, ite_eq_right h]

private theorem mass_mono (r : Reference) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1)
    {E H : Set Frame} (subset : E ⊆ H) : eventMass r t E ≤ eventMass r t H := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro d _
  have hw := mul_nonneg (weights_nonneg t lo hi d.1) (weights_nonneg t lo hi d.2)
  by_cases he : recordedProduct r d ∈ E
  · simp [he, subset he]
  · by_cases hh : recordedProduct r d ∈ H <;> simp [he, hh, hw]

private theorem mass_compl (r : Reference) (t : ℝ) (E : Set Frame) :
    eventMass r t E + eventMass r t Eᶜ = 1 := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib, ← pair_weight_sum t]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases x : recordedProduct r d ∈ E <;> simp [x]

def sharedMass (E : Set Frame) : ℝ := by
  classical
  exact if (1 : Frame) ∈ E then 1 else 0

theorem full_product_total_variation (r : Reference) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    IsGreatest
      {z : ℝ | ∃ E : Set Frame, z =
        |sharedMass E - eventMass r t E|}
      (1 - classReturn t (turnClass r)) := by
  classical
  have natom : eventMass r t ({1} : Set Frame) = classReturn t (turnClass r) :=
    (identity_event_mass r t).trans (native_return_formula t r)
  have pos (E : Set Frame) : 0 ≤ eventMass r t E := by
    have empty : eventMass r t ∅ = 0 := by simp [eventMass]
    rw [← empty]
    exact mass_mono r t lo hi (Set.empty_subset _)
  have upper (E : Set Frame) : eventMass r t E ≤ 1 := by
    linarith [mass_compl r t E, pos Eᶜ]
  refine ⟨⟨{1}, ?_⟩, ?_⟩
  · rw [← natom, sharedMass, ite_eq_left (Set.mem_singleton _), abs_of_nonneg (sub_nonneg.mpr (upper _))]
  · rintro z ⟨E,rfl⟩
    by_cases contains : (1 : Frame) ∈ E
    · have mono : eventMass r t ({1} : Set Frame) ≤ eventMass r t E :=
        mass_mono r t lo hi (Set.singleton_subset_iff.mpr contains)
      rw [sharedMass, ite_eq_left contains, abs_of_nonneg (sub_nonneg.mpr (upper _)), ← natom]
      linarith
    · have mono : eventMass r t E ≤ eventMass r t ({1} : Set Frame)ᶜ := by
        apply mass_mono r t lo hi
        intro x hx h
        exact contains ((Set.mem_singleton_iff.mp h) ▸ hx)
      rw [sharedMass, ite_eq_right contains, zero_sub, abs_neg, abs_of_nonneg (pos E), ← natom]
      linarith [mass_compl r t ({1} : Set Frame)]

private theorem edge_class_best (t : ℝ) (hp : 0 < t) (hlt : t < 1) (kind : Turn) (hk : kind ≠ .edgeHalf) :
    classReturn t .edgeHalf < classReturn t kind := by
  have e1 : 0 < t * (6-5*t) := mul_pos hp (by linarith)
  have e2 : 0 < t * (1-t) := mul_pos hp (by linarith)
  have e3 : 0 < t^2 := sq_pos_of_pos hp
  cases kind <;> simp_all [classReturn] <;> nlinarith

/-- The edge half turn has the smallest return probability under independent sampled frames. -/
theorem edge_best (r u : Reference) (t : ℝ) (hp : 0 < t) (hlt : t < 1)
    (edge : turnClass r = .edgeHalf) (other : turnClass u ≠ .edgeHalf) :
    eventMass r t {1} < eventMass u t {1} := by
  rw [identity_event_mass, identity_event_mass, native_return_formula, native_return_formula, edge]
  exact edge_class_best t hp hlt (turnClass u) other

theorem edge_gap_at_singular : 1 - classReturn (3/4) .edgeHalf = 13/16 := by
  norm_num [classReturn]

private theorem calibration_formula (t α : ℝ) :
    let e := mixedNonreturn t α .edgeHalf
    let b := mixedNonreturn t α .third
    let Δ := e-b
    Δ = (1-α)*t^2/9 ∧ e+11*Δ = 2*(1-α)*t ∧
      (0 < Δ → 18*Δ/(e+11*Δ) = t ∧ (e+11*Δ)^2/(36*Δ) = 1-α) ∧
      (Δ = 0 ↔ t = 0 ∨ α = 1) ∧
      (Δ = 0 → e = 0 ∧ b = 0) := by
  let e := mixedNonreturn t α .edgeHalf
  let b := mixedNonreturn t α .third
  let Δ := e-b
  change Δ = (1-α)*t^2/9 ∧ e+11*Δ = 2*(1-α)*t ∧ _
  have ed : Δ = (1-α)*t^2/9 := by unfold Δ e b mixedNonreturn classReturn; ring
  have es : e+11*Δ = 2*(1-α)*t := by unfold Δ e b mixedNonreturn classReturn; ring
  have border : Δ = 0 ↔ t = 0 ∨ α = 1 := by
    rw [ed, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
      · norm_num at h
    · rintro (h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl (by linarith))
  refine ⟨ed,es,?_,border,?_⟩
  · intro positive
    have ht : t ≠ 0 := fun h => positive.ne' (border.2 (Or.inl h))
    have ha : 1-α ≠ 0 := fun h => positive.ne' (border.2 (Or.inr (by linarith)))
    change 18*Δ/(e+11*Δ) = t ∧ (e+11*Δ)^2/(36*Δ) = 1-α
    rw [es, ed]
    constructor <;> field_simp [ht, ha] <;> ring
  · intro h
    rcases border.1 h with rfl | rfl <;> norm_num [e,b,mixedNonreturn,classReturn]

def mixedEventMass (r : Reference) (t α : ℝ) (E : Set Frame) : ℝ :=
  α * sharedMass E + (1-α) * eventMass r t E

theorem mixture_nonreturn_calibration (r : Reference) (t α : ℝ) :
    mixedEventMass r t α ({1} : Set Frame)ᶜ = mixedNonreturn t α (turnClass r) := by
  have shared : sharedMass ({1} : Set Frame)ᶜ = 0 := by
    classical
    simp [sharedMass]
  have collision : eventMass r t {1} = classReturn t (turnClass r) :=
    (identity_event_mass r t).trans (native_return_formula t r)
  have mass : eventMass r t ({1} : Set Frame)ᶜ = 1 - classReturn t (turnClass r) := by
    linarith [mass_compl r t ({1} : Set Frame)]
  rw [mixedEventMass, mixedNonreturn, shared, mul_zero, zero_add, mass]

/-- Two physical nonreturn events with common slip and sharing rates calibrate both rates. -/
theorem calibration (edge third : Reference) (hr : turnClass edge = .edgeHalf)
    (hs : turnClass third = .third) (t α : ℝ) :
    let e := mixedEventMass edge t α ({1} : Set Frame)ᶜ
    let b := mixedEventMass third t α ({1} : Set Frame)ᶜ
    let Δ := e-b
    Δ = (1-α)*t^2/9 ∧ e+11*Δ = 2*(1-α)*t ∧
      (0 < Δ → 18*Δ/(e+11*Δ) = t ∧ (e+11*Δ)^2/(36*Δ) = 1-α) ∧
      (Δ = 0 ↔ t = 0 ∨ α = 1) ∧
      (Δ = 0 → e = 0 ∧ b = 0) := by
  simp only [mixture_nonreturn_calibration, hr, hs]
  exact calibration_formula t α

theorem shared_frames_return (r : Reference) (s : Option Slip) :
    recordedProduct r (s,s) = 1 := (observed_inverse_product r s s).2 rfl

theorem edge_total_variation_at_singular (r : Reference) (h : turnClass r = .edgeHalf) :
    IsGreatest {z : ℝ | ∃ E : Set Frame, z = |sharedMass E - eventMass r (3/4) E|} (13/16) := by
  have formula := full_product_total_variation r (3/4) (by norm_num) (by norm_num)
  rw [h, edge_gap_at_singular] at formula
  exact formula

end
end D5.S3.Geometry.UnitQuaternions.Holonomy.InverseFrameReturn
