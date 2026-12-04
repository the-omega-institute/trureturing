/- GID: D5/S3/Combinatorics/MeshPattern/ConcreteMarkingStates
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/ConcreteMarkingStates
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Realize the 1041 marking states and their direct and skew transitions. -/

/- Four-slot audit disposition: https://github.com/the-omega-institute/trureturing/issues/39907. -/

import D5.S3.Combinatorics.MeshPattern.MeshPartialMarks
import D5.S3.Combinatorics.MeshPattern.SeparableHistogram

/-!
# Concrete marking states for Gao–Kitaev–Li–Li

The finite marking model of trureturing #39907 for the increasing length-two
mesh patterns in arXiv:2610.08865v1.
-/

namespace GaoConcreteMarkingStates

open GaoMeshPartialMarks
open D5.S1.Words.Patterns.Separable.CutFactorization (Avoider blockSum)
open D5.S1.Words.Patterns.Separable.MinimumCutKernel (identityAvoider)
open D5.S3.Combinatorics.MeshPattern.SeparableHistogram
open D5.S3.Combinatorics.MeshPattern.Class69InvolutionRefutation (box IsOccurrence occ)
open scoped BigOperators

set_option autoImplicit false

/-- The possible occupied cells of a degree-`d` state. -/
abbrev Grid (d : ℕ) := Fin (d + 1) × Fin (d + 1)

/-- The zero-mark state, the single-mark masks, and the two-mark order/mask states.
For degree two, `true` encodes 12 and `false` encodes 21. -/
abbrev Q := Unit ⊕ (Finset (Grid 1) ⊕ (Bool × Finset (Grid 2)))

def q₀ : Q := .inl ()

def qStar : Q := .inr (.inl ∅)

theorem card_Q : Fintype.card Q = 1041 := by
  simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_finset]

def degree : Q → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem degree_le (q : Q) : degree q ≤ 2 := by
  rcases q with _ | (_ | _) <;> simp [degree]

def increasingPair : Q → Bool
  | .inr (.inr (inc, _)) => inc
  | _ => false

private def gridEmbedding (d : ℕ) : Grid d ↪ ℕ × ℕ where
  toFun c := (c.1.val, c.2.val)
  inj' := fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def occupied : Q → Finset (ℕ × ℕ)
  | .inl _ => {(0, 0)}
  | .inr (.inl E) => E.map (gridEmbedding 1)
  | .inr (.inr (_, E)) => E.map (gridEmbedding 2)

private def onGrid (d : ℕ) (E : Finset (ℕ × ℕ)) : Finset (Grid d) :=
  Finset.univ.filter fun c => gridEmbedding d c ∈ E

private theorem map_onGrid {d : ℕ} {E : Finset (ℕ × ℕ)}
    (bounded : ∀ c ∈ E, c.1 ≤ d ∧ c.2 ≤ d) :
    (onGrid d E).map (gridEmbedding d) = E := by
  ext c
  simp only [Finset.mem_map, onGrid, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, h, rfl⟩
    exact h
  · intro h
    exact ⟨(⟨c.1, Nat.lt_succ_of_le (bounded c h).1⟩, ⟨c.2, Nat.lt_succ_of_le (bounded c h).2⟩), h, rfl⟩

private def pack (d : ℕ) (inc : Bool) (E : Finset (ℕ × ℕ)) : Q :=
  match d with
  | 0 => q₀
  | 1 => .inr (.inl (onGrid 1 E))
  | 2 => .inr (.inr (inc, onGrid 2 E))
  | _ + 3 => q₀

private theorem degree_pack (d : ℕ) (hd : d ≤ 2) (inc : Bool) (E : Finset (ℕ × ℕ)) :
    degree (pack d inc E) = d := by
  interval_cases d <;> rfl

private theorem increasing_pack (d : ℕ) (inc : Bool) (E : Finset (ℕ × ℕ)) :
    increasingPair (pack d inc E) = (decide (d = 2) && inc) := by
  rcases d with _ | (_ | (_ | d)) <;> simp [pack, q₀, increasingPair]

private theorem occupied_pack {d : ℕ} (hd : d ≤ 2) (inc : Bool) {E : Finset (ℕ × ℕ)}
    (bounded : ∀ c ∈ E, c.1 ≤ d ∧ c.2 ≤ d) (zero : d = 0 → E = {(0, 0)}) :
    occupied (pack d inc E) = E := by
  interval_cases d
  · exact (zero rfl).symm
  · exact map_onGrid bounded
  · exact map_onGrid bounded

private def hasOrigin {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∃ x ∈ A, cell π A x = (0, 0)

private instance {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    Decidable (hasOrigin π A) := by unfold hasOrigin; infer_instance

/-- On positive-size permutations every component is the registered marking datum.
At size zero the empty marking is assigned the same zero-mark coordinate. -/
def state {n : ℕ} (π : Equiv.Perm (Fin n)) (m : MarkedPositions n) : Q :=
  pack m.val.card (decide (hasOrigin π m.val)) (hull π m.val)

theorem degree_state {n : ℕ} (π : Equiv.Perm (Fin n)) (m : MarkedPositions n) :
    degree (state π m) = m.val.card :=
  degree_pack _ m.property _ _

private theorem cell_le_card {n : ℕ} (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    (cell π A x).1 ≤ A.card ∧ (cell π A x).2 ≤ A.card :=
  ⟨Finset.card_filter_le _ _, Finset.card_filter_le _ _⟩

theorem occupied_state {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (m : MarkedPositions n) :
    occupied (state π m) = hull π m.val := by
  apply occupied_pack m.property
  · intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    exact cell_le_card π m.val x
  · intro h
    rw [Finset.card_eq_zero.mp h, hull_empty π hn]

/-- The selected order at total degree two. -/
def joinedOrder (sign : Bool) (a b : Q) : Bool :=
  if degree a = 2 then increasingPair a
  else if degree b = 2 then increasingPair b
  else !sign

/-- The union of occupied boxes translated into the parent grid. -/
def joinedBoxes (sign : Bool) (a b : Q) : Finset (ℕ × ℕ) :=
  (occupied a).image (shift 0 (if sign then degree b else 0)) ∪
    (occupied b).image (shift (degree a) (if sign then 0 else degree a))

/-- Signed sum of the selected orders and union of the translated occupied cells.
False denotes direct sum. True denotes skew sum. -/
def transition (sign : Bool) (a b : Q) : Option Q :=
  let d := degree a + degree b
  if d ≤ 2 then some (pack d (joinedOrder sign a b) (joinedBoxes sign a b)) else none

theorem transition_defined (sign : Bool) (a b : Q) :
    (transition sign a b).isSome ↔ degree a + degree b ≤ 2 := by
  by_cases h : degree a + degree b ≤ 2 <;> simp [transition, h]

theorem transition_degree (sign : Bool) (a b : Q) :
    (transition sign a b).map degree =
      if degree a + degree b ≤ 2 then some (degree a + degree b) else none := by
  by_cases h : degree a + degree b ≤ 2 <;> simp [transition, h, degree_pack]

private theorem map_grid_bounded {d : ℕ} (E : Finset (Grid d)) {c : ℕ × ℕ}
    (hc : c ∈ E.map (gridEmbedding d)) : c.1 ≤ d ∧ c.2 ≤ d := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hc
  exact ⟨Nat.le_of_lt_succ p.1.isLt, Nat.le_of_lt_succ p.2.isLt⟩

private theorem occupied_bounded (q : Q) {c : ℕ × ℕ} (hc : c ∈ occupied q) :
    c.1 ≤ degree q ∧ c.2 ≤ degree q := by
  rcases q with _ | (E | ⟨_, E⟩)
  · obtain rfl : c = (0, 0) := Finset.mem_singleton.mp hc
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · exact map_grid_bounded E hc
  · exact map_grid_bounded E hc

private theorem joinedBoxes_bounded (sign : Bool) (a b : Q) :
    ∀ c ∈ joinedBoxes sign a b, c.1 ≤ degree a + degree b ∧ c.2 ≤ degree a + degree b := by
  intro c hc
  rcases Finset.mem_union.mp hc with left | right
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp left
    have bounds := occupied_bounded a hp
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true, shift] <;> omega
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp right
    have bounds := occupied_bounded b hp
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true, shift] <;> omega

private theorem joinedBoxes_zero (sign : Bool) (a b : Q) (h : degree a + degree b = 0) :
    joinedBoxes sign a b = {(0, 0)} := by
  have zero_a : degree a = 0 := by omega
  have zero_b : degree b = 0 := by omega
  rcases a with ⟨⟨⟩⟩ | (_ | _) <;> simp [degree] at zero_a
  rcases b with ⟨⟨⟩⟩ | (_ | _) <;> simp [degree] at zero_b
  simp [joinedBoxes, occupied, degree, shift]

/-- On the entire finite state space, translated boxes stay inside the target grid,
and with two selected positions the order is the signed sum of the selected orders. -/
theorem transition_exact (sign : Bool) (a b : Q) (h : degree a + degree b ≤ 2) :
    ∃ q, transition sign a b = some q ∧ degree q = degree a + degree b ∧
      occupied q = joinedBoxes sign a b ∧
      (degree q = 2 → increasingPair q = joinedOrder sign a b) := by
  let q := pack (degree a + degree b) (joinedOrder sign a b) (joinedBoxes sign a b)
  have hd : degree q = degree a + degree b := degree_pack _ h _ _
  refine ⟨q, ite_eq_left h, hd, ?_, ?_⟩
  · exact occupied_pack h _ (joinedBoxes_bounded sign a b) (joinedBoxes_zero sign a b)
  · intro hq
    have total : degree a + degree b = 2 := hd.symm.trans hq
    simp only [q, increasing_pack, total, decide_true, Bool.true_and]

private theorem mem_join_left {i j : ℕ} (A : Finset (Fin i)) (B : Finset (Fin j)) (x : Fin i) :
    Fin.castAdd j x ∈ joinMarks A B ↔ x ∈ A := by
  change Fin.castAddEmb j x ∈ A.map (Fin.castAddEmb j) ∪ B.map (Fin.natAddEmb i) ↔ x ∈ A
  rw [Finset.mem_union, Finset.mem_map', Finset.mem_map]
  refine or_iff_left ?_
  rintro ⟨y, _, h⟩
  have hv : i + y.val = x.val := congrArg Fin.val h
  omega

private theorem mem_join_right {i j : ℕ} (A : Finset (Fin i)) (B : Finset (Fin j)) (y : Fin j) :
    Fin.natAdd i y ∈ joinMarks A B ↔ y ∈ B := by
  change Fin.natAddEmb i y ∈ A.map (Fin.castAddEmb j) ∪ B.map (Fin.natAddEmb i) ↔ y ∈ B
  rw [Finset.mem_union, Finset.mem_map', Finset.mem_map]
  refine or_iff_right ?_
  rintro ⟨x, _, h⟩
  have hv : x.val = i + y.val := congrArg Fin.val h
  omega

private theorem shift_origin (dx dy : ℕ) (c : ℕ × ℕ) :
    shift dx dy c = (0, 0) ↔ c = (0, 0) ∧ dx = 0 ∧ dy = 0 := by
  rcases c with ⟨x, y⟩
  simp only [shift, Prod.mk.injEq, Nat.add_eq_zero_iff]
  tauto

private theorem origin_join {i j : ℕ} (sign : Bool) (α : Equiv.Perm (Fin i))
    (β : Equiv.Perm (Fin j)) (A : Finset (Fin i)) (B : Finset (Fin j)) :
    hasOrigin (blockSum sign α β) (joinMarks A B) ↔
      (hasOrigin α A ∧ (if sign then B.card else 0) = 0) ∨
        (hasOrigin β B ∧ A.card = 0) := by
  obtain ⟨_, ranksLeft, ranksRight⟩ := blockSum_hull_and_order sign α β A B
  constructor
  · rintro ⟨z, selected, origin⟩
    revert selected origin
    refine Fin.addCases (fun x selected origin => Or.inl ?_)
      (fun y selected origin => Or.inr ?_) z
    · rw [ranksLeft, shift_origin] at origin
      exact ⟨⟨x, (mem_join_left A B x).mp selected, origin.1⟩, origin.2.2⟩
    · rw [ranksRight, shift_origin] at origin
      exact ⟨⟨y, (mem_join_right A B y).mp selected, origin.1⟩, origin.2.1⟩
  · rintro (⟨⟨x, hx, origin⟩, shiftZero⟩ | ⟨⟨y, hy, origin⟩, shiftZero⟩)
    · refine ⟨Fin.castAdd j x, (mem_join_left A B x).mpr hx, ?_⟩
      rw [ranksLeft, shift_origin]
      exact ⟨origin, rfl, shiftZero⟩
    · refine ⟨Fin.natAdd i y, (mem_join_right A B y).mpr hy, ?_⟩
      rw [ranksRight, shift_origin]
      exact ⟨origin, shiftZero, by simp [shiftZero]⟩

private theorem origin_of_card_one {n : ℕ} (π : Equiv.Perm (Fin n)) {A : Finset (Fin n)}
    (h : A.card = 1) : hasOrigin π A := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
  exact ⟨x, Finset.mem_singleton_self _, by simp [cell, Finset.filter_singleton]⟩

private theorem no_origin_of_card_zero {n : ℕ} (π : Equiv.Perm (Fin n)) {A : Finset (Fin n)}
    (h : A.card = 0) : ¬hasOrigin π A := by
  rw [Finset.card_eq_zero.mp h]
  simp [hasOrigin]

private theorem order_transport {i j : ℕ} (sign : Bool) (α : Equiv.Perm (Fin i))
    (β : Equiv.Perm (Fin j)) (A : MarkedPositions i) (B : MarkedPositions j)
    (total : A.val.card + B.val.card = 2) :
    joinedOrder sign (state α A) (state β B) =
      decide (hasOrigin (blockSum sign α β) (joinMarks A.val B.val)) := by
  simp only [joinedOrder, degree_state]
  simp only [state, increasing_pack]
  rw [Bool.decide_congr (origin_join sign α β A.val B.val)]
  by_cases left : A.val.card = 2
  · have right : B.val.card = 0 := by omega
    simp [left, right]
  · by_cases right : B.val.card = 2
    · have leftZero : A.val.card = 0 := by omega
      simp [leftZero, right, no_origin_of_card_zero α leftZero]
    · have leftOne : A.val.card = 1 := by omega
      have rightOne : B.val.card = 1 := by omega
      cases sign <;> simp [leftOne, rightOne, origin_of_card_one α leftOne]

/-- The registered transition is exact for both signs on every pair of positive-size
permutations and every admissible pair of child markings. -/
theorem transition_join {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (sign : Bool)
    (α : Equiv.Perm (Fin i)) (β : Equiv.Perm (Fin j))
    (A : MarkedPositions i) (B : MarkedPositions j)
    (total : A.val.card + B.val.card ≤ 2) :
    transition sign (state α A) (state β B) =
      some (state (blockSum sign α β)
        ⟨joinMarks A.val B.val, (card_joinMarks _ _).trans_le total⟩) := by
  have boxes : joinedBoxes sign (state α A) (state β B) =
      hull (blockSum sign α β) (joinMarks A.val B.val) := by
    simpa only [joinedBoxes, occupied_state hi, occupied_state hj, degree_state] using
      (blockSum_hull_and_order sign α β A.val B.val).1.symm
  simp only [transition, degree_state, total, ite_true, boxes]
  conv_rhs =>
    unfold state
    simp only [Subtype.coe_mk, card_joinMarks]
  by_cases h : A.val.card + B.val.card = 2
  · rw [order_transport sign α β A B h]
  · have smaller : A.val.card + B.val.card = 0 ∨ A.val.card + B.val.card = 1 := by omega
    rcases smaller with h0 | h1
    · simp only [h0, pack]
    · simp only [h1, pack]

private theorem split_join {i j : ℕ} (m : MarkedPositions (i + j)) :
    joinMarks (splitMarkings i j m).val.1.val (splitMarkings i j m).val.2.val = m.val := by
  let ab := splitMarkings i j m
  have inverse := congrArg Subtype.val ((splitMarkings i j).symm_apply_apply m)
  change ((ab.val.1.val.disjSum ab.val.2.val).map finSumFinEquiv.toEmbedding) = m.val at inverse
  rw [Finset.map_disjSum, Finset.disjUnion_eq_union] at inverse
  exact inverse

theorem transition_split {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (sign : Bool)
    (α : Equiv.Perm (Fin i)) (β : Equiv.Perm (Fin j)) (m : MarkedPositions (i + j)) :
    transition sign (state α (splitMarkings i j m).val.1)
      (state β (splitMarkings i j m).val.2) = some (state (blockSum sign α β) m) := by
  rw [transition_join hi hj sign α β _ _ (splitMarkings i j m).property]
  congr 2
  exact Subtype.ext (split_join m)

private theorem card_pair {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    ({i, j} : Finset (Fin n)).card = 2 :=
  Finset.card_eq_two.mpr ⟨i, j, h, rfl⟩

private theorem filter_card_pair {n : ℕ} {i j : Fin n} (h : i ≠ j)
    (P : Fin n → Prop) [DecidablePred P] :
    (({i, j} : Finset (Fin n)).filter P).card =
      (if P i then 1 else 0) + (if P j then 1 else 0) := by
  by_cases hi : P i <;> by_cases hj : P j <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hi, hj, h]

private theorem cell_eq_box {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (h : i ≠ j) (r : Fin n) : cell π {i, j} r = box π i j r := by
  simp only [cell, box, filter_card_pair h]

private theorem origin_pair {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i < j) :
    hasOrigin π {i, j} ↔ π i < π j := by
  have hd : i ≠ j := ne_of_lt h
  have values : π i ≠ π j := fun eq => hd (π.injective eq)
  unfold hasOrigin
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, rfl | rfl, origin⟩
    · rw [cell_eq_box π hd] at origin
      by_contra hval
      have hji : π j < π x := lt_of_le_of_ne (le_of_not_gt hval) values.symm
      simp [box, hji, not_lt_of_ge h.le] at origin
    · rw [cell_eq_box π hd] at origin
      simp [box, h] at origin
  · intro hval
    refine ⟨i, Or.inl rfl, ?_⟩
    rw [cell_eq_box π hd]
    simp [box, not_lt_of_ge h.le, not_lt_of_ge hval.le]

/-- The increasing tag recognizes exactly an ordered increasing two-point marking. -/
theorem tag_state {n : ℕ} (π : Equiv.Perm (Fin n)) (m : MarkedPositions n) :
    increasingPair (state π m) = true ↔
      ∃ ij : Fin n × Fin n, m.val = {ij.1, ij.2} ∧ ij.1 < ij.2 ∧ π ij.1 < π ij.2 := by
  simp only [state, increasing_pack, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hcard, origin⟩
    obtain ⟨i, j, hne, marks⟩ := Finset.card_eq_two.mp hcard
    rcases hne.lt_or_gt with hij | hji
    · exact ⟨(i, j), marks, hij, (origin_pair π hij).mp (marks ▸ origin)⟩
    · have swapped : m.val = {j, i} := marks.trans (Finset.pair_comm i j)
      exact ⟨(j, i), swapped, hji, (origin_pair π hji).mp (swapped ▸ origin)⟩
  · rintro ⟨⟨i, j⟩, marks, hij, hval⟩
    rw [marks]
    exact ⟨card_pair (ne_of_lt hij), (origin_pair π hij).mpr hval⟩

theorem occupied_pair {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (m : MarkedPositions n) (i j : Fin n) (hij : i < j) (marks : m.val = {i, j}) :
    occupied (state π m) = pairBoxes π i j := by
  rw [occupied_state hn, marks]
  unfold hull pairBoxes
  have remaining :
      (Finset.univ \ ({i, j} : Finset (Fin n))) = (Finset.univ.erase i).erase j := by
    ext r
    simp [and_comm]
  rw [remaining]
  rw [show cell π {i, j} = box π i j from funext (cell_eq_box π (ne_of_lt hij))]

/-- The initial vector has one empty marking and one singleton marking. -/
theorem singletonVector_state :
    singletonVector (state (identityAvoider 1).val) =
      fun q => (if q₀ = q then 1 else 0) + (if qStar = q then 1 else 0) := by
  have noMark : state (identityAvoider 1).val ⟨∅, by simp⟩ = q₀ := rfl
  have fullMark : state (identityAvoider 1).val ⟨{0}, by simp⟩ = qStar := by
    have h : ({(0 : Fin 1)} : Finset (Fin 1)) = Finset.univ := by
      ext r
      have : r = 0 := Subsingleton.elim _ _
      simp [this]
    have empty : hull (identityAvoider 1).val {(0 : Fin 1)} = ∅ := by
      rw [h, hull, Finset.sdiff_self, Finset.image_empty]
    simp [state, pack, empty, onGrid, qStar]
  funext q
  rw [singletonVector, noMark, fullMark]

end GaoConcreteMarkingStates
