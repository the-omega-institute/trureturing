/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact phase masses force four planar address digits and distinguish the central prefix. -/

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

set_option autoImplicit false
set_option relaxedAutoImplicit false


abbrev Coordinate := Fin 3
abbrev Digit := Fin 4
abbrev Phase := Fin 10
abbrev Vertex := Coordinate → ℕ
abbrev Frame := Coordinate → Vertex
abbrev Address (n : ℕ) := Fin (4 ^ n)

def root : Frame := ![![1,0,0], ![0,1,0], ![0,0,1]]

def child (A : Frame) (d : Digit) : Frame :=
  let a := A 0
  let b := A 1
  let c := A 2
  let ab := a+b
  let bc := b+c
  let ca := c+a
  ![![a,ab,ca], ![ab,b,bc], ![ca,bc,c], ![bc,ca,ab]] d

def frameAt : ℕ → ℕ → Frame
  | 0, _ => root
  | n+1, i => child (frameAt n (i/4)) ⟨i % 4, Nat.mod_lt _ (by decide)⟩

def height (v : Vertex) : ℕ := v 0 + v 1 + v 2

def determinant (A : Frame) : ℤ :=
  let a : Coordinate → ℤ := fun k => A 0 k
  let b : Coordinate → ℤ := fun k => A 1 k
  let c : Coordinate → ℤ := fun k => A 2 k
  a 0 * (b 1 * c 2 - b 2 * c 1) +
    a 1 * (b 2 * c 0 - b 0 * c 2) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def area (A : Frame) : ℚ :=
  (determinant A).natAbs / ((height (A 0) : ℚ) * height (A 1) * height (A 2))

def cellArea {n : ℕ} (w : Address n) : ℚ := area (frameAt n w)

def phaseMass {n : ℕ} (decode : Address n → Phase) (label : Phase) : ℚ :=
  ∑ w : Address n, if decode w = label then cellArea w else 0

/-- The real and imaginary coordinates of the ten rational unit phases. -/
def phaseCoordinates : Phase → ℚ × ℚ :=
  ![(1,0),(-1,0),(0,1),(0,-1),(3/5,4/5),(3/5,-4/5),
    (-3/5,4/5),(-3/5,-4/5),(-4/5,3/5),(-4/5,-3/5)]

theorem coordinates_distinct_and_unit :
    (∀ a b : Phase, phaseCoordinates a = phaseCoordinates b → a = b) ∧
      ∀ a : Phase, (phaseCoordinates a).1^2 + (phaseCoordinates a).2^2 = 1 := by
  decide +kernel

def rationalUnitCircle : Set (ℚ × ℚ) := {z | z.1^2 + z.2^2 = 1}

/-- Each observed phase label represents a rational point on the unit circle. -/
theorem coordinates_on_unit_circle (p : Phase) : phaseCoordinates p ∈ rationalUnitCircle :=
  coordinates_distinct_and_unit.2 p

def targetNumerator : Phase → ℕ := ![358,288,204,204,300,300,225,225,100,100]
def targetMass (p : Phase) : ℚ := (targetNumerator p : ℚ) / 2304

def realizesTarget {n : ℕ} (decode : Address n → Phase) : Prop :=
  ∀ p : Phase, phaseMass decode p = targetMass p

private def rows : Fin 16 → (Fin 16 → Phase) :=
  ![![6,6,6,6,2,2,2,2,0,0,0,0,6,6,6,6],
    ![5,4,5,4,0,0,0,0,1,1,1,1,1,1,1,1],
    ![5,7,6,8,3,3,3,3,7,7,7,7,1,1,1,1],
    ![7,7,7,7,4,4,4,4,4,4,4,4,7,7,7,7],
    ![0,0,0,0,3,4,1,9,1,1,1,1,0,0,0,0],
    ![4,4,4,4,2,2,2,2,8,8,8,8,0,0,0,0],
    ![4,4,4,4,9,3,0,8,5,5,5,5,1,1,1,1],
    ![0,0,0,0,4,4,4,4,5,5,5,5,1,1,1,1],
    ![9,9,9,9,4,4,4,4,3,7,3,1,5,5,5,5],
    ![0,0,0,0,1,1,1,1,1,8,6,3,7,7,7,7],
    ![3,3,3,3,8,8,8,8,5,5,5,5,3,3,3,3],
    ![9,9,9,9,4,4,4,4,1,1,1,1,4,4,4,4],
    ![0,1,7,9,1,8,7,0,7,4,3,0,7,7,1,7],
    ![4,1,5,7,5,3,7,5,1,9,1,7,4,0,4,5],
    ![6,1,1,3,7,3,0,4,0,1,0,8,1,7,5,0],
    ![2,2,4,4,0,1,2,1,4,7,3,0,7,6,7,7]]

def tableReader (w : Address 4) : Phase :=
  rows ⟨w.val / 16, by omega⟩ ⟨w.val % 16, by omega⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
/-- The supplied four-digit table has exactly the ten prescribed planar masses. -/
theorem table_mass (p : Phase) : phaseMass tableReader p = targetMass p := by
  have h : ∀ i : Phase, phaseMass tableReader i = targetMass i := by decide +kernel
  exact h p

theorem four_digit_reader : realizesTarget tableReader := table_mass

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
private theorem first_three_denominator : ∀ (d : Fin 4) (w : Address d.1),
    (141120 * cellArea w).den = 1 := by
  decide +kernel

private theorem integer_of_den_one (r : ℚ) (h : r.den = 1) : (r.num : ℚ) = r := by
  have e := Rat.num_div_den r
  rw [h, Nat.cast_one, div_one] at e
  exact e

theorem fewer_digits_impossible (n : ℕ) (hn : n < 4) (decode : Address n → Phase) :
    ¬ realizesTarget decode := by
  intro h
  have di := first_three_denominator ⟨n,hn⟩
  let k (w : Address n) : ℤ := if decode w = 6 then (141120 * cellArea w).num else 0
  let total : ℤ := ∑ w : Address n, k w
  have hk : (total : ℚ) = (141120 : ℚ) * phaseMass decode 6 := by
    dsimp only [total]
    push_cast
    unfold phaseMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases eq : decode w = 6
    · simpa [k, eq] using integer_of_den_one _ (di w)
    · simp [k,eq]
  have rhs : (141120 : ℚ) * targetMass 6 = 55125 / 4 := by decide +kernel
  rw [h 6, rhs] at hk
  have bad := congrArg Rat.den hk
  rw [Rat.den_intCast] at bad
  exact (by decide +kernel : (1 : ℕ) ≠ (55125 / 4 : ℚ).den) bad

theorem exact_depth : IsLeast {n : ℕ | ∃ decode : Address n → Phase, realizesTarget decode} 4 := by
  refine ⟨⟨tableReader,four_digit_reader⟩,?_⟩
  rintro n ⟨decode, holds⟩
  by_contra! small
  exact fewer_digits_impossible n small decode holds

def centralPrefix (w : Address 4) : Prop := 252 ≤ w.val
deriving instance Decidable for centralPrefix

private def commonDenominator : ℕ := 173145772800
private def areaWeight (w : Address 4) : ℕ := ((commonDenominator:ℚ) * cellArea w).num.natAbs

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
private theorem area_weight_certificate : ∀ w : Address 4,
    ((areaWeight w : ℕ) : ℚ) = (commonDenominator:ℚ) * cellArea w ∧
      ((areaWeight w : ℕ) : ZMod 2) = if centralPrefix w then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
theorem central_descendant_mass : ∀ w : Address 4, centralPrefix w → cellArea w = 1/256 := by
  decide +kernel

def centralCount (decode : Address 4 → Phase) (p : Phase) : ℕ :=
  (Finset.univ.filter (fun w => centralPrefix w ∧ decode w = p)).card

theorem rare_class_odd (decode : Address 4 → Phase) (p : Phase)
    (h : phaseMass decode p = 25/256) : Odd (centralCount decode p) := by
  let selected : Finset (Address 4) := Finset.univ.filter (fun w => decode w = p)
  have sum : ((∑ w ∈ selected, areaWeight w : ℕ) : ℚ) = commonDenominator * phaseMass decode p := by
    push_cast
    simp_rw [(area_weight_certificate _).1, ← Finset.mul_sum]
    unfold phaseMass selected
    rw [Finset.sum_filter]
  have weights : (∑ w ∈ selected, areaWeight w) = 16908766875 := by
    apply Nat.cast_injective (R := ℚ)
    rw [sum, h]
    norm_num [commonDenominator]
  have castCount : (centralCount decode p : ZMod 2) = ∑ w ∈ selected, (areaWeight w : ZMod 2) := by
    simp_rw [(area_weight_certificate _).2]
    rw [Finset.sum_boole]
    have filters : selected.filter centralPrefix =
        Finset.univ.filter (fun w => centralPrefix w ∧ decode w = p) := by
      ext w
      simp [selected, and_comm]
    rw [filters]
    rfl
  rw [← Nat.cast_sum, weights] at castCount
  have residue : (centralCount decode p : ZMod 2) = 1 := by
    rw [show ((16908766875 : ℕ) : ZMod 2) = 1 by decide +kernel] at castCount
    exact castCount
  have eq := congrArg ZMod.val residue
  change (centralCount decode p : ZMod 2).val = (1 : ZMod 2).val at eq
  rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod] at eq
  exact Nat.odd_iff.mpr eq

theorem any_four_digit_reader_refines_center (decode : Address 4 → Phase) (h : realizesTarget decode) :
    Odd (centralCount decode 6) ∧ Odd (centralCount decode 7) ∧
      ∃ a b : Address 4, centralPrefix a ∧ centralPrefix b ∧ decode a ≠ decode b := by
  have hm (p : Phase) (hp : p = 6 ∨ p = 7) : phaseMass decode p = 25/256 := by
    rcases hp with hp | hp <;> subst p <;> rw [h] <;> decide +kernel
  have odd6 := rare_class_odd decode 6 (hm 6 (Or.inl rfl))
  have odd7 := rare_class_odd decode 7 (hm 7 (Or.inr rfl))
  refine ⟨odd6,odd7,?_⟩
  have positive (p : Phase) (o : Odd (centralCount decode p)) : 0 < centralCount decode p := by
    obtain ⟨k,hk⟩ := o
    omega
  obtain ⟨a,ha⟩ : (Finset.univ.filter (fun w : Address 4 => centralPrefix w ∧ decode w = 6)).Nonempty :=
    Finset.card_pos.mp (positive 6 odd6)
  obtain ⟨b,hb⟩ : (Finset.univ.filter (fun w : Address 4 => centralPrefix w ∧ decode w = 7)).Nonempty :=
    Finset.card_pos.mp (positive 7 odd7)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact ⟨a,b,ha.1,hb.1, by rw [ha.2,hb.2]; decide⟩

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
