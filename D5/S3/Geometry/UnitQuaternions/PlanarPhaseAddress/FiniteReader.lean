/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.exact_depth; instance=D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/FiniteReader.table_checked
   digest: Exact phase masses force four planar address digits and distinguish the central prefix. -/

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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

private theorem height_add (x y : Vertex) : height (x + y) = height x + height y := by
  simp only [height, Pi.add_apply]
  omega

private theorem child_determinant (A : Frame) (d : Digit) :
    determinant (child A d) = (if d = 3 then 2 else 1) * determinant A := by
  fin_cases d <;>
    norm_num [determinant, child, Pi.add_apply, Nat.cast_add] <;> ring

private def childHeightVector (heights : Coordinate → ℕ) (d : Digit) : Coordinate → ℕ :=
  let a := heights 0
  let b := heights 1
  let c := heights 2
  ![![a,a+b,c+a], ![a+b,b,b+c], ![c+a,b+c,c], ![b+c,c+a,a+b]] d

private theorem child_heights (A : Frame) (d : Digit) :
    (fun i => height (child A d i)) = childHeightVector (fun i => height (A i)) d := by
  fin_cases d <;> funext i <;> fin_cases i <;> simp [child, height_add, childHeightVector]

private theorem central_heights (A : Frame) (a : ℕ) (heights : ∀ i, height (A i) = a) :
    ∀ i, height (child A 3 i) = 2*a := by
  intro i
  have h := congrFun (child_heights A 3) i
  fin_cases i <;> simp [childHeightVector, heights, two_mul] at h ⊢ <;> exact h

private theorem equal_height_children_area (A : Frame) (a : ℕ) (heights : ∀ i, height (A i) = a)
    (d : Digit) : area (child A d) = area A / 4 := by
  unfold area
  rw [child_determinant]
  simp only [heights, Int.natAbs_mul]
  fin_cases d <;> simp [child, height_add, heights, Nat.cast_add] <;> rw [div_div]
  · congr 1
    ring
  · congr 1
    ring
  · congr 1
    ring
  · by_cases hzero : a = 0
    · simp [hzero]
    · have qa : (a : ℚ) ≠ 0 := by exact_mod_cast hzero
      field_simp
      ring

private theorem root_heights (i : Coordinate) : height (root i) = 1 := by
  fin_cases i <;> decide

-- The determinant and heights suffice to check the area. No projective vertex
-- coordinates have to be retained when checking a whole finite reader.
private def areaState : ℕ → ℕ → (Coordinate → ℕ) × ℕ
  | 0, _ => (fun _ => 1, 1)
  | n + 1, i =>
    let parent := areaState n (i / 4)
    let d : Digit := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
    (childHeightVector parent.1 d, (if d = 3 then 2 else 1) * parent.2)

private theorem areaState_correct (n i : ℕ) :
    areaState n i = (fun j => height (frameAt n i j), (determinant (frameAt n i)).natAbs) := by
  induction n generalizing i with
  | zero =>
    apply Prod.ext
    · funext j
      exact (root_heights j).symm
    · change (1 : ℕ) = (determinant root).natAbs
      decide +kernel
  | succ n ih =>
    unfold areaState frameAt
    rw [ih, child_determinant, Int.natAbs_mul, child_heights]
    simp only
    split <;> rfl

private def checkedCellArea {n : ℕ} (w : Address n) : ℚ :=
  let state := areaState n w.val
  (state.2 : ℚ) / ((state.1 0 : ℚ) * state.1 1 * state.1 2)

private theorem checkedCellArea_eq {n : ℕ} (w : Address n) : checkedCellArea w = cellArea w := by
  unfold checkedCellArea cellArea area
  rw [areaState_correct]

private def checkAddresses {n : ℕ} (accept : Address n → Bool) : Bool :=
  (List.ofFn accept).all id

private theorem checkAddresses_iff {n : ℕ} (accept : Address n → Bool) :
    checkAddresses accept = true ↔ ∀ w, accept w = true := by
  unfold checkAddresses
  rw [List.all_eq_true]
  constructor
  · intro checked w
    exact checked _ (List.mem_ofFn.mpr ⟨w, rfl⟩)
  · intro checked value member
    obtain ⟨w, rfl⟩ := List.mem_ofFn.mp member
    exact checked w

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

private def addCell (bins : Vector ℚ 10) (cell : Phase × ℚ) : Vector ℚ 10 :=
  bins.set cell.1 (bins[cell.1.val] + cell.2)

private theorem fold_read (cells : List (Phase × ℚ)) (bins : Vector ℚ 10) (p : Phase) :
    (cells.foldl addCell bins)[p.val] =
      bins[p.val] + (cells.map (fun cell => if cell.1 = p then cell.2 else 0)).sum := by
  induction cells generalizing bins with
  | nil => simp
  | cons cell tail ih =>
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, addCell]
      by_cases same : cell.1 = p
      · subst p
        simp [add_assoc]
      · have distinct : cell.1.val ≠ p.val := fun h => same (Fin.ext h)
        simp [same, distinct]

/-- Tally every decoded cell once, keeping one exact rational mass per label. -/
private def histogram {n : ℕ} (decode : Address n → Phase) : Vector ℚ 10 :=
  (List.ofFn fun w : Address n => (decode w, checkedCellArea w)).foldl addCell (Vector.replicate 10 0)

private theorem histogram_correct {n : ℕ} (decode : Address n → Phase) (p : Phase) :
    (histogram decode)[p.val] = phaseMass decode p := by
  rw [histogram, fold_read, List.map_ofFn, List.sum_ofFn]
  simp [phaseMass, checkedCellArea_eq]

/-- Check all target masses using the single-pass tally. -/
private def accepts {n : ℕ} (decode : Address n → Phase) (target : Phase → ℚ) : Bool :=
  let bins := histogram decode
  (List.ofFn fun p : Phase => decide (bins[p.val] = target p)).all id

private theorem accepts_iff {n : ℕ} (decode : Address n → Phase) (target : Phase → ℚ) :
    accepts decode target = true ↔ ∀ p, phaseMass decode p = target p := by
  unfold accepts
  rw [List.all_eq_true]
  constructor
  · intro checked p
    have member : decide ((histogram decode)[p.val] = target p) ∈
        List.ofFn (fun q : Phase => decide ((histogram decode)[q.val] = target q)) :=
      List.mem_ofFn.mpr ⟨p, rfl⟩
    have equal := of_decide_eq_true (checked _ member)
    simpa only [histogram_correct] using equal
  · intro exactMass answer member
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp member
    simp [histogram_correct, exactMass p]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
theorem table_checked : accepts tableReader targetMass = true := by
  decide +kernel

theorem table_mass (p : Phase) : phaseMass tableReader p = targetMass p :=
  (accepts_iff tableReader targetMass).mp table_checked p

theorem four_digit_reader : realizesTarget tableReader := table_mass

set_option maxRecDepth 40000 in
set_option maxHeartbeats 9000000 in
private theorem first_three_denominator (d : Fin 4) (w : Address d.1) :
    (141120 * cellArea w).den = 1 := by
  let acceptsDenominator : Address d.1 → Bool := fun a =>
    decide ((141120 * checkedCellArea a).den = 1)
  have fits : checkAddresses acceptsDenominator = true := by
    fin_cases d <;> decide +kernel
  have exactDenominator := of_decide_eq_true ((checkAddresses_iff _).mp fits w)
  simpa only [checkedCellArea_eq] using exactDenominator

/-- The least common denominator of the 64 depth-three areas is 141120. -/
theorem depth_three_common_denominator (D : ℕ) :
    (∀ w : Address 3, (cellArea w).den ∣ D) ↔ 141120 ∣ D := by
  constructor
  · intro common
    have d330 := common (60 : Address 3)
    have d030 := common (12 : Address 3)
    have d001 := common (1 : Address 3)
    have d010 := common (4 : Address 3)
    rw [show (cellArea (60 : Address 3)).den = 64 by decide +kernel] at d330
    rw [show (cellArea (12 : Address 3)).den = 98 by decide +kernel] at d030
    rw [show (cellArea (1 : Address 3)).den = 72 by decide +kernel] at d001
    rw [show (cellArea (4 : Address 3)).den = 105 by decide +kernel] at d010
    have combined := Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd d330 d030) d001) d010
    convert combined using 1
    decide +kernel
  · intro multiple w
    let testDenominator : Address 3 → Bool := fun a => decide ((checkedCellArea a).den ∣ 141120)
    have checked : checkAddresses testDenominator = true := by decide +kernel
    have clears := of_decide_eq_true ((checkAddresses_iff _).mp checked w)
    rw [checkedCellArea_eq] at clears
    exact clears.trans multiple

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
private theorem area_weight_certificate (w : Address 4) :
    ((areaWeight w : ℕ) : ℚ) = (commonDenominator:ℚ) * cellArea w ∧
      ((areaWeight w : ℕ) : ZMod 2) = if centralPrefix w then 1 else 0 := by
  let acceptable : Address 4 → Bool := fun a =>
    let mass : ℚ := commonDenominator * checkedCellArea a
    let weight := mass.num.natAbs
    decide (((weight : ℕ) : ℚ) = mass ∧
      ((weight : ℕ) : ZMod 2) = if centralPrefix a then 1 else 0)
  have checked : checkAddresses acceptable = true := by decide +kernel
  have exactWeight := of_decide_eq_true ((checkAddresses_iff _).mp checked w)
  simpa only [checkedCellArea_eq, areaWeight] using exactWeight

theorem central_descendant_mass : ∀ w : Address 4, centralPrefix w → cellArea w = 1/256 := by
  intro w central
  have prefixValue : w.val / 4 = 63 := by
    have bound : w.val < 256 := w.isLt
    change 252 ≤ w.val at central
    omega
  change area (child (frameAt 3 (w.val / 4)) ⟨w.val % 4, _⟩) = _
  rw [prefixValue]
  let A : Frame := child (child (child root 3) 3) 3
  change area (child A ⟨w.val % 4, _⟩) = _
  have h1 : ∀ i, height (child root 3 i) = 2 := central_heights root 1 root_heights
  have h2 : ∀ i, height (child (child root 3) 3 i) = 4 :=
    central_heights (child root 3) 2 h1
  have h3 : ∀ i, height (A i) = 8 := central_heights _ 4 h2
  rw [equal_height_children_area A 8 h3, equal_height_children_area _ 4 h2,
    equal_height_children_area _ 2 h1, equal_height_children_area _ 1 root_heights]
  rw [show area root = 1 by decide +kernel]
  norm_num


/-- The reduced denominator of an off-center cell has at most seven factors of two. -/
theorem off_center_dyadic_bound (w : Address 4) (offCenter : ¬ centralPrefix w) :
    ¬ 256 ∣ (cellArea w).den := by
  obtain ⟨scaled, parity⟩ := area_weight_certificate w
  rw [ite_eq_right offCenter] at parity
  have evenWeight : Even (areaWeight w) := by
    have residue := congrArg ZMod.val parity
    rw [ZMod.val_natCast, ZMod.val_zero] at residue
    exact Nat.even_iff.mpr residue
  obtain ⟨k, halves⟩ := evenWeight
  have halfMass : cellArea w = Rat.divInt (k : ℤ) (86572886400 : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    apply (eq_div_iff (by norm_num : (86572886400 : ℚ) ≠ 0)).mpr
    rw [halves, Nat.cast_add] at scaled
    norm_num [commonDenominator] at scaled
    linarith
  have denominator : (cellArea w).den ∣ 86572886400 := by
    apply Int.natCast_dvd_natCast.mp
    rw [halfMass]
    exact Rat.den_dvd _ _
  exact fun full => (by decide +kernel : ¬ (256 : ℕ) ∣ 86572886400) (full.trans denominator)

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
