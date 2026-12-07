/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/SharedFrameMarker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A co-moving cyclic marker attains the exact joint variation of two edge half turns and recovers the missing symmetric entries. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
import D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions

open Matrix
open scoped Matrix

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Geometry.UnitQuaternions.Holonomy.OctantTraceFrame
  (Axis Reference rotation signed_axis_references column rowSign sign coefficient)

abbrev Frame := Matrix Axis Axis ℤ
abbrev Record := Frame × Frame
abbrev Draw := Fin 8

def drawRef (d : Draw) : Reference :=
  ![(false,0,false,false),(false,0,false,false),
    (true,0,false,false),(true,0,false,true),(true,1,false,true),
    (true,1,true,false),(true,2,false,false),(true,2,true,false)] d

def sampledFrame (d : Draw) : Frame := rotation (drawRef d)

def transport {K : Type*} [CommRing K] (A U : Matrix Axis Axis K) : Matrix Axis Axis K :=
  Uᵀ * A * U

def cyclic : Frame := !![0,0,1; 1,0,0; 0,1,0]

def halfTurn (normal : Axis) (negative : Bool) : Frame := fun i j =>
  if i = j then (if i = normal then -1 else 0)
  else if i = normal ∨ j = normal then 0 else if negative then -1 else 1

def path (normal : Axis) (negative : Bool) (u : Draw) : Frame :=
  transport (halfTurn normal negative) (sampledFrame u)

def record (normal : Axis) (negative : Bool) (v u : Draw) : Record :=
  (transport cyclic (sampledFrame v), path normal negative u)

def frobenius {K : Type*} [CommRing K] (A B : Matrix Axis Axis K) : K :=
  ∑ i, ∑ j, A i j * B i j

def score (p : Record) : ℤ := frobenius p.1 p.2

private def signedAxis (r : Reference) : Axis ≃ Axis where
  toFun := column r.1 r.2.1
  invFun := fun a => if r.1 then r.2.1 - a else a - r.2.1
  left_inv := by
    intro a
    cases r with
    | mk odd panel => cases odd <;> simp [column, sub_sub_cancel, add_sub_cancel_left]
  right_inv := by
    intro a
    cases r with
    | mk odd panel => cases odd <;> simp [column, sub_sub_cancel, add_sub_cancel]

private def SignedUnit (value : ℤ) : Prop := value = 1 ∨ value = -1

private theorem rowSign_unit (r : Reference) (i : Axis) : SignedUnit (rowSign r.1 r.2.2 i) := by
  rcases r with ⟨odd, shift, a, b⟩
  cases odd <;> cases a <;> cases b <;> fin_cases i <;> simp [SignedUnit, rowSign, sign]

private def DirectedUnit (A : Frame) : Prop :=
  (∀ i, A i i = 0) ∧
    ∀ i j, i ≠ j → (A i j = 0 ∧ SignedUnit (A j i)) ∨ (SignedUnit (A i j) ∧ A j i = 0)

private theorem directed_cyclic : DirectedUnit cyclic := by
  constructor
  · intro i
    fin_cases i <;> rfl
  · intro i j distinct
    fin_cases i <;> fin_cases j <;> simp_all [cyclic, SignedUnit]

private theorem sandwich (U A : Frame) (axes : Axis ≃ Axis) (signs : Axis → ℤ)
    (entries : ∀ i j, U i j = if j = axes i then signs i else 0) (i j : Axis) :
    (U * A * Uᵀ) i j = signs i * A (axes i) (axes j) * signs j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, entries, Finset.sum_ite_eq',
    mul_ite, ite_mul, mul_zero, zero_mul]

private theorem directed_sandwich (U A : Frame) (axes : Axis ≃ Axis) (signs : Axis → ℤ)
    (entries : ∀ i j, U i j = if j = axes i then signs i else 0)
    (signUnits : ∀ i, SignedUnit (signs i)) (directed : DirectedUnit A) :
    DirectedUnit (U * A * Uᵀ) := by
  have norm (i j : Axis) {x : ℤ} (hx : SignedUnit x) : SignedUnit (signs i * x * signs j) := by
    rcases signUnits i with p | p <;> rcases signUnits j with q | q <;>
      rcases hx with h | h <;> norm_num [SignedUnit, p, q, h]
  constructor
  · intro i
    simp only [sandwich U A axes signs entries, directed.1, mul_zero, zero_mul]
  · intro i j distinct
    simp only [sandwich U A axes signs entries]
    rcases directed.2 (axes i) (axes j) (fun eq => distinct (axes.injective eq)) with pair | pair
    · exact Or.inl ⟨by simp [pair.1], norm _ _ pair.2⟩
    · exact Or.inr ⟨norm _ _ pair.1, by simp [pair.2]⟩

private theorem standard_row (r : Reference) (i j : Axis) :
    rotation r i j = if j = signedAxis r i then rowSign r.1 r.2.2 i else 0 := rfl

private theorem transpose_row (r : Reference) (i j : Axis) :
    (rotation r)ᵀ i j =
      if j = (signedAxis r).symm i then rowSign r.1 r.2.2 ((signedAxis r).symm i) else 0 := by
  rw [Matrix.transpose_apply, standard_row]
  by_cases equal : j = (signedAxis r).symm i
  · subst j
    simp
  · have unequal : i ≠ signedAxis r j := fun eq => equal
      (by rw [eq]; exact ((signedAxis r).symm_apply_apply j).symm)
    simp [equal, unequal]

private theorem trace_form (A B : Frame) : frobenius A B = (Aᵀ * B).trace := by
  simp only [frobenius, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobenius_conjugate (A B U : Frame) :
    frobenius A (Uᵀ * B * U) = frobenius (U * A * Uᵀ) B := by
  rw [trace_form, trace_form]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  calc
    _ = ((Aᵀ * Uᵀ * B) * U).trace := congrArg Matrix.trace (by simp [Matrix.mul_assoc])
    _ = (U * (Aᵀ * Uᵀ * B)).trace := Matrix.trace_mul_comm _ _
    _ = _ := congrArg Matrix.trace (by simp [Matrix.mul_assoc])

private theorem directed_edge (A : Frame) (hA : DirectedUnit A) (normal : Axis) (negative : Bool) :
    SignedUnit (frobenius A (halfTurn normal negative)) := by
  have sums (i j : Axis) (distinct : i ≠ j) :
      SignedUnit (A i j + A j i) := by
    rcases hA.2 i j distinct with low | high
    · simpa [low.1] using low.2
    · simpa [high.2] using high.1
  have signed (z : ℤ) (h : SignedUnit z) :
      SignedUnit ((if negative then -1 else 1) * z) := by
    cases negative <;> rcases h with val | val <;> simp [SignedUnit, val]
  fin_cases normal
  · convert signed _ (sums 1 2 (by decide)) using 1
    simp [frobenius, halfTurn, Fin.sum_univ_succ, hA.1]
    cases negative <;> simp [add_comm]
  · convert signed _ (sums 0 2 (by decide)) using 1
    simp [frobenius, halfTurn, Fin.sum_univ_succ, hA.1]
    cases negative <;> simp [add_comm]
  · convert signed _ (sums 0 1 (by decide)) using 1
    simp [frobenius, halfTurn, Fin.sum_univ_succ, hA.1]
    cases negative <;> simp <;> ac_rfl

private theorem transported_marker (v : Draw) : DirectedUnit (transport cyclic (sampledFrame v)) := by
  let V := rotation (drawRef v)
  have h := directed_sandwich Vᵀ cyclic (signedAxis (drawRef v)).symm
    (fun i => rowSign (drawRef v).1 (drawRef v).2.2 ((signedAxis (drawRef v)).symm i))
    (transpose_row _) (fun i => rowSign_unit _ _) directed_cyclic
  simpa only [transport, sampledFrame, Matrix.transpose_transpose] using h

theorem scalar_is_sign (normal : Axis) (negative : Bool) (v u : Draw) :
    score (record normal negative v u) = 1 ∨ score (record normal negative v u) = -1 := by
  let U := rotation (drawRef u)
  let marker := transport cyclic (sampledFrame v)
  change SignedUnit (frobenius marker (Uᵀ * halfTurn normal negative * U))
  rw [frobenius_conjugate]
  exact directed_edge _ (directed_sandwich U _ (signedAxis (drawRef u)) _
    (standard_row _) (rowSign_unit _) (transported_marker v)) _ _

theorem shared_score (normal : Axis) (u : Draw) (negative : Bool) :
    score (record normal negative u u) = if negative then -1 else 1 := by
  let U := rotation (drawRef u)
  change frobenius (Uᵀ * cyclic * U) (Uᵀ * halfTurn normal negative * U) = _
  have left : Uᵀ * U = 1 := (signed_axis_references.1 _).1
  have right := mul_eq_one_comm.mp left
  rw [frobenius_conjugate]
  have restore : U * (Uᵀ * cyclic * U) * Uᵀ = cyclic := by
    calc
      _ = (U * Uᵀ) * cyclic * (U * Uᵀ) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [right, one_mul, mul_one]
  rw [restore]
  fin_cases normal <;> cases negative <;> decide +kernel

-- A signed axis relabeling sends the edge normal with the rows and flips the
-- orientation precisely when the signs on the other two axes disagree.
private def flipsEdge (r : Reference) (normal : Axis) : Bool :=
  decide (rowSign r.1 r.2.2 (normal+1) * rowSign r.1 r.2.2 (normal+2) = -1)

private theorem other_axes {n a b : Axis} (distinct : a ≠ b) (ha : a ≠ n) (hb : b ≠ n) :
    (a = n+1 ∧ b = n+2) ∨ (a = n+2 ∧ b = n+1) := by
  fin_cases n <;> fin_cases a <;> fin_cases b <;> simp_all

private theorem transported_half_turn (r : Reference) (n : Axis) (negative : Bool) :
    transport (halfTurn n negative) (rotation r) =
      halfTurn (signedAxis r n) (Bool.xor negative (flipsEdge r n)) := by
  let axes := signedAxis r
  let ε (k : Axis) := rowSign r.1 r.2.2 k
  have entry (i j : Axis) :
      transport (halfTurn n negative) (rotation r) i j =
        ε (axes.symm i) * halfTurn n negative (axes.symm i) (axes.symm j) * ε (axes.symm j) := by
    have eq := sandwich (rotation r)ᵀ (halfTurn n negative) axes.symm
      (fun k => ε (axes.symm k)) (transpose_row r) i j
    simpa only [transport, Matrix.transpose_transpose] using eq
  have normal_iff (i : Axis) : axes.symm i = n ↔ i = axes n := by
    constructor
    · intro eq
      simpa using congrArg axes eq
    · rintro rfl
      exact axes.symm_apply_apply n
  have square (a : Axis) : ε a * (-1) * ε a = -1 := by
    rcases rowSign_unit r a with val | val <;> simp [ε] at val ⊢ <;> simp [val]
  have product : ε (n+1) * (if negative then -1 else 1) * ε (n+2) =
      (if Bool.xor negative (flipsEdge r n) then -1 else 1) := by
    rcases rowSign_unit r (n+1) with h | h <;> rcases rowSign_unit r (n+2) with k | k <;>
      cases negative <;> norm_num [ε, flipsEdge, h, k]
  ext i j
  rw [entry]
  change ε (axes.symm i) * halfTurn n negative (axes.symm i) (axes.symm j) * ε (axes.symm j) =
    halfTurn (axes n) (Bool.xor negative (flipsEdge r n)) i j
  by_cases same : i = j
  · subst j
    by_cases norm : i = axes n
    · simpa [halfTurn, (normal_iff i).mpr norm, norm] using square (axes.symm i)
    · simp [halfTurn, normal_iff, norm]
  · have inverse_ne : axes.symm i ≠ axes.symm j := fun eq => same (axes.symm.injective eq)
    by_cases hits : i = axes n ∨ j = axes n
    · simp only [halfTurn, ite_eq_right same, ite_eq_right inverse_ne, normal_iff, ite_eq_left hits, mul_zero, zero_mul]
    · have outside := not_or.mp hits
      have hi : axes.symm i ≠ n := fun eq => outside.1 ((normal_iff i).mp eq)
      have hj : axes.symm j ≠ n := fun eq => outside.2 ((normal_iff j).mp eq)
      simp only [halfTurn, ite_eq_right inverse_ne, ite_eq_right same, ite_eq_right (not_or_intro hi hj), ite_eq_right hits]
      rcases other_axes inverse_ne hi hj with ⟨left,right⟩ | ⟨left,right⟩
      · rw [left,right]
        exact product
      · rw [left,right]
        simpa only [mul_comm, mul_left_comm, mul_assoc] using product

noncomputable section

private def eventIndicator {T : Type*} (E : Set T) (x : T) : ℝ := by
  classical
  exact if x ∈ E then 1 else 0

def pathMass (normal : Axis) (negative : Bool) (E : Set Frame) : ℝ :=
  (∑ u : Draw, eventIndicator E (path normal negative u)) / 8

private theorem neg_axis_one : (-1 : Axis) = 2 := by decide +kernel
private theorem neg_axis_two : (-2 : Axis) = 1 := by decide +kernel

/-- Each of the two initial edge orientations has mass one quarter. Each of
the four orientations on the other two edges has mass one eighth. -/
theorem path_mass_profile (normal : Axis) (negative : Bool) (E : Set Frame) :
    pathMass normal negative E =
      ∑ n : Axis, (if n = normal then 1/4 else 1/8) *
        (eventIndicator E (halfTurn n false) + eventIndicator E (halfTurn n true)) := by
  unfold pathMass
  simp_rw [path, sampledFrame, transported_half_turn]
  fin_cases normal <;> cases negative <;>
    norm_num [drawRef, flipsEdge, signedAxis, column, rowSign, sign, Fin.sum_univ_succ, Bool.xor] <;>
    (try simp only [neg_axis_one, neg_axis_two]) <;> ring

/-- The path-only laws agree on every event, including events with outcomes outside the cube group. -/
theorem identical_path_laws (normal : Axis) (E : Set Frame) :
    pathMass normal false E = pathMass normal true E := by
  rw [path_mass_profile, path_mass_profile]

def independentMass (normal : Axis) (negative : Bool) (E : Set Record) : ℝ :=
  (∑ v : Draw, ∑ u : Draw, eventIndicator E (record normal negative v u)) / 64

def sharedMass (normal : Axis) (negative : Bool) (E : Set Record) : ℝ :=
  (∑ u : Draw, eventIndicator E (record normal negative u u)) / 8

def mixtureMass (normal : Axis) (negative : Bool) (alpha : ℝ) (E : Set Record) : ℝ :=
  (1-alpha) * independentMass normal negative E + alpha * sharedMass normal negative E

def positiveScore : Set Record := {x | 0 < score x}

private theorem same_independent_mass (normal : Axis) (E : Set Record) :
    independentMass normal false E = independentMass normal true E := by
  unfold independentMass
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  let marker := transport cyclic (sampledFrame v)
  let projected : Set Frame := {P | (marker, P) ∈ E}
  have equal := identical_path_laws normal projected
  change (∑ u : Draw, eventIndicator E (record normal false v u)) / 8 =
    (∑ u : Draw, eventIndicator E (record normal true v u)) / 8 at equal
  linarith

private theorem indicator_bounds {T : Type*} (E : Set T) (x : T) :
    0 ≤ eventIndicator E x ∧ eventIndicator E x ≤ 1 := by
  classical
  unfold eventIndicator
  split <;> norm_num

private theorem shared_mass_bounds (normal : Axis) (negative : Bool) (E : Set Record) :
    0 ≤ sharedMass normal negative E ∧ sharedMass normal negative E ≤ 1 := by
  constructor
  · unfold sharedMass
    exact div_nonneg (Finset.sum_nonneg (fun u _ => (indicator_bounds E (record normal negative u u)).1))
      (by norm_num)
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2
    calc
      _ ≤ ∑ _u : Draw, (1 : ℝ) :=
        Finset.sum_le_sum (fun u _ => (indicator_bounds E (record normal negative u u)).2)
      _ = 1 * 8 := by norm_num

theorem positive_score_mass (normal : Axis) (negative : Bool) (alpha : ℝ) :
    mixtureMass normal negative alpha positiveScore = if negative then (1-alpha)/2 else (1+alpha)/2 := by
  classical
  have hs (u : Draw) : eventIndicator positiveScore (record normal negative u u) =
      if negative then 0 else 1 := by
    cases negative <;> simp [eventIndicator, positiveScore, shared_score]
  have hi (v : Draw) : ∑ u : Draw, eventIndicator positiveScore (record normal negative v u) = 4 := by
    let marker := transport cyclic (sampledFrame v)
    let positive : Set Frame := {P | 0 < frobenius marker P}
    have directed := transported_marker v
    have zeroDiagonal (i : Axis) : marker i i = 0 := directed.1 i
    have unitMass (n : Axis) :
        eventIndicator positive (halfTurn n false) + eventIndicator positive (halfTurn n true) = 1 := by
      have opposite : frobenius marker (halfTurn n true) = -frobenius marker (halfTurn n false) := by
        fin_cases n <;> simp [frobenius, halfTurn, Fin.sum_univ_succ, zeroDiagonal] <;> ring
      rcases directed_edge marker directed n false with h | h <;>
        norm_num [eventIndicator, positive, opposite, h]
    have mass := path_mass_profile normal negative positive
    simp_rw [unitMass, mul_one] at mass
    have count : (∑ n : Axis, (if n = normal then 1/4 else 1/8 : ℝ)) = 1/2 := by
      fin_cases normal <;> norm_num [Fin.sum_univ_succ]
    rw [count] at mass
    change (∑ u : Draw, eventIndicator positiveScore (record normal negative v u)) / 8 = 1/2 at mass
    linarith
  unfold mixtureMass sharedMass independentMass
  simp_rw [hi, hs]
  cases negative <;> norm_num <;> ring

/-- The absolute difference is at most alpha on every event and is attained by the scalar event. -/
theorem full_joint_total_variation (normal : Axis) (alpha : ℝ)
    (nonneg : 0 ≤ alpha) (_leOne : alpha ≤ 1) :
    (∀ E : Set Record, |mixtureMass normal false alpha E - mixtureMass normal true alpha E| ≤ alpha) ∧
      |mixtureMass normal false alpha positiveScore - mixtureMass normal true alpha positiveScore| = alpha := by
  constructor
  · intro E
    have pos := shared_mass_bounds normal false E
    have neg := shared_mass_bounds normal true E
    have factor : mixtureMass normal false alpha E - mixtureMass normal true alpha E =
        alpha * (sharedMass normal false E - sharedMass normal true E) := by
      unfold mixtureMass
      rw [same_independent_mass]
      ring
    rw [factor, abs_mul, abs_of_nonneg nonneg]
    exact mul_le_of_le_one_right nonneg (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [positive_score_mass, positive_score_mass]
    norm_num
    rw [show (1+alpha)/2 - (1-alpha)/2 = alpha by ring, abs_of_nonneg nonneg]

def equalPriorSuccess (normal : Axis) (alpha : ℝ) (guessPositive : Set Record) : ℝ :=
  (mixtureMass normal false alpha guessPositive + (1 - mixtureMass normal true alpha guessPositive)) / 2

theorem equal_prior_optimum (normal : Axis) (alpha : ℝ) (nonneg : 0 ≤ alpha) (leOne : alpha ≤ 1) :
    (∀ E : Set Record, equalPriorSuccess normal alpha E ≤ (1+alpha)/2) ∧
      equalPriorSuccess normal alpha positiveScore = (1+alpha)/2 := by
  refine ⟨?_, ?_⟩
  · intro E
    have bound := (abs_le.mp ((full_joint_total_variation normal alpha nonneg leOne).1 E)).2
    unfold equalPriorSuccess
    linarith
  · unfold equalPriorSuccess
    rw [positive_score_mass, positive_score_mass]
    norm_num
    ring

end

noncomputable section

abbrev RealFrame := Matrix Axis Axis ℝ

private def realFrame (M : Frame) : RealFrame := M.map (Int.castRingHom ℝ)

private theorem real_orthogonal (d : Draw) :
    (realFrame (sampledFrame d))ᵀ * realFrame (sampledFrame d) = 1 := by
  have h : (sampledFrame d)ᵀ * sampledFrame d = 1 := (signed_axis_references.1 (drawRef d)).1
  have cast : ((sampledFrame d)ᵀ * sampledFrame d).map (Int.castRingHom ℝ) = 1 := by
    rw [h]
    exact Matrix.map_one _ (map_zero (Int.castRingHom ℝ)) (map_one (Int.castRingHom ℝ))
  rw [Matrix.map_mul, Matrix.transpose_map] at cast
  exact cast

private theorem frobenius_trace (A B : RealFrame) : frobenius A B = (Aᵀ * B).trace := by
  simp only [frobenius, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem transport_preserves_frobenius (A B U : RealFrame) (hu : Uᵀ * U = 1) :
    frobenius (transport A U) (transport B U) = frobenius A B := by
  rw [frobenius_trace, frobenius_trace]
  have hu' := mul_eq_one_comm.mp hu
  have product : (transport A U)ᵀ * transport B U = Uᵀ * ((Aᵀ * B) * U) := by
    simp only [transport, transpose_mul, transpose_transpose, mul_assoc]
    rw [← mul_assoc U Uᵀ (B * U), hu', one_mul]
  rw [product, ← mul_assoc Uᵀ (Aᵀ * B) U, trace_mul_comm _ U, ← mul_assoc U Uᵀ _, hu', one_mul]

def mean (A : RealFrame) : RealFrame :=
  fun i j => (∑ d : Draw, transport A (realFrame (sampledFrame d)) i j) / 8

private theorem mean_eq_singular_average (A : RealFrame) :
    mean A = SingularTangentContinuation.Kernel.singularAverage A := by
  open SingularTangentContinuation.Kernel in
  have ticket (d : Draw) :
      realFrame (sampledFrame d) =
        ![1,1,xQuarterᵀ,xQuarter,zQuarterᵀ,zQuarter,yQuarter,yQuarterᵀ] d := by
    fin_cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [realFrame, sampledFrame, drawRef, rotation, coefficient, column, rowSign, sign,
        xQuarter, yQuarter, zQuarter, quarterTurn] <;> decide +kernel
  ext i j
  simp [mean, ticket, transport, SingularTangentContinuation.Kernel.singularAverage,
    Fin.sum_univ_succ, Matrix.add_apply]
  ring

private theorem mean_skew_entries (A : RealFrame) (i j : Axis) :
    mean A i j - mean A j i = (A i j - A j i) / 2 := by
  rw [mean_eq_singular_average, SingularTangentContinuation.Kernel.singular_average_eq_read]
  by_cases same : i = j
  · subst j
    simp
  · simp [SingularTangentContinuation.Kernel.singularRead, same, Ne.symm same]
    ring

def signChange : Axis → Frame :=
  ![1, !![1,0,0; 0,-1,0; 0,0,-1], !![-1,0,0; 0,1,0; 0,0,-1]]

def chosenMarker (k : Axis) : RealFrame := realFrame (transport cyclic (signChange k))

def symmetricEntries (A : RealFrame) : Axis → ℝ :=
  ![(A 0 1 + A 1 0)/2, (A 1 2 + A 2 1)/2, (A 2 0 + A 0 2)/2]

def correctedReading (A : RealFrame) (d : Draw) (k : Axis) : ℝ :=
  frobenius (transport (chosenMarker k) (realFrame (sampledFrame d)))
    (transport A (realFrame (sampledFrame d))) -
      frobenius (chosenMarker k) (mean A - (mean A)ᵀ)

theorem corrected_rows (A : RealFrame) (d : Draw) :
    let x := symmetricEntries A
    correctedReading A d 0 = x 0 + x 1 + x 2 ∧
      correctedReading A d 1 = -x 0 + x 1 - x 2 ∧
      correctedReading A d 2 = -x 0 - x 1 + x 2 := by
  dsimp only
  simp only [correctedReading, transport_preserves_frobenius _ _ _ (real_orthogonal d)]
  simp [frobenius, chosenMarker, symmetricEntries, realFrame, signChange, cyclic, transport,
    Matrix.mul_apply, Fin.sum_univ_succ, mean_skew_entries]
  exact ⟨by ring, by ring, by ring⟩

/-- Three corrected scalar readings recover the symmetric off-diagonal part, and fewer
linear readings of those three entries have a nonzero kernel. -/
theorem three_markers_recover (A : RealFrame) (d₀ d₁ d₂ : Draw) :
    symmetricEntries A 0 = -(correctedReading A d₁ 1 + correctedReading A d₂ 2)/2 ∧
      symmetricEntries A 1 = (correctedReading A d₀ 0 + correctedReading A d₁ 1)/2 ∧
      symmetricEntries A 2 = (correctedReading A d₀ 0 + correctedReading A d₂ 2)/2 ∧
      (∀ n : ℕ, n < 3 → ∀ reads : (Axis → ℝ) →ₗ[ℝ] (Fin n → ℝ),
        ∃ entries : Axis → ℝ, entries ≠ 0 ∧ reads entries = 0) := by
  rw [(corrected_rows A d₀).1, (corrected_rows A d₁).2.1, (corrected_rows A d₂).2.2]
  refine ⟨by ring, by ring, by ring, fun n fewer reads => ?_⟩
  by_contra! noKernel
  have injective : Function.Injective reads := by
    intro x y same
    by_contra distinct
    exact noKernel (x-y) (sub_ne_zero.mpr distinct) (by rw [map_sub, same, sub_self])
  have dimension := LinearMap.finrank_le_finrank_of_injective injective
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at dimension
  omega


end

end D5.S3.Geometry.UnitQuaternions.Holonomy.SharedFrameMarker
