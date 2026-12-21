/- GID: D5/S3/Combinatorics/Graph/Distances/ExactFour/OrderTenChecker
   generality: G
   mirror-B: none(waiver:covered-by-exact-four-result-blueprint)
   mirror-E: none(waiver:proof-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Distances/ExactFour/OrderTenRelabel.orderTen_deletion_of_check; instance=D5/S3/Combinatorics/Graph/Distances/ExactFour/Certificates.orderTen_deletion
   digest: A basis, three outside masks and three outside edges determine the distinguishing masks in the join. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFourChecker
import all D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension

/-! # Deletion checker for graphs of order ten

A basis, three outside masks and three outside edges determine the distinguishing masks in the join.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour

/-- Sorted choices remove the duplicate orderings of an outside triple. -/
def outsideTriples (A : Fin 7 → Mask 7) : List (Mask 7 × Mask 7 × Mask 7) :=
  let candidates := admissibleMasks A
  candidates.flatMap fun a =>
    (candidates.filter fun b => a < b && decide (4 ≤ weight (a ^^^ b))).flatMap fun b =>
      (candidates.filter fun c => b < c && decide (4 ≤ weight (a ^^^ c)) && decide (4 ≤ weight (b ^^^ c))).map
        fun c => (a, b, c)

@[simp] theorem mem_outsideTriples (A : Fin 7 → Mask 7) (a b c : Mask 7) :
    (a, b, c) ∈ outsideTriples A ↔
      maskCompatible A a ∧ maskCompatible A b ∧ maskCompatible A c ∧
      a < b ∧ b < c ∧ separated a b ∧ separated a c ∧ separated b c := by
  simp [outsideTriples, mem_admissibleMasks, separated, and_assoc, and_left_comm, and_comm]

def fullRows (A : Fin 7 → Mask 7) (B : Fin 3 → Mask 7) (C : Fin 3 → Mask 3) (i : Fin 10) : Mask 10 :=
  if hi : i.val < 7 then
    let j : Fin 7 := ⟨i.val, hi⟩
    (encode fun c => (B c).getLsbD j) ++ A j
  else
    let j : Fin 3 := ⟨i.val - 7, by omega⟩
    C j ++ B j

def oldJoinMask (R : Fin 10 → Mask 10) (i j : Fin 10) : Mask 11 :=
  (R i ^^^ R j ||| singleton i ||| singleton j).setWidth 11

def newJoinMask (R : Fin 10 → Mask 10) (i : Fin 10) : Mask 11 :=
  (1 : Mask 1) ++ ~~~(R i)

def joinPairMasks (R : Fin 10 → Mask 10) : List (Mask 11) :=
  let vertices := List.finRange 10
  vertices.flatMap (fun i => (vertices.filter (i < ·)).map (oldJoinMask R i)) ++
    vertices.map (newJoinMask R)

def tightUnion {w : ℕ} (pairs : List (Mask w)) : Mask w :=
  pairs.foldl (fun covered m => if weight m = 4 then covered ||| m else covered) 0

def deletionOK (R : Fin 10 → Mask 10) : Bool :=
  let pairs := joinPairMasks R
  !(pairs.all fun m => 4 ≤ weight m) || decide (tightUnion pairs ≠ BitVec.allOnes 11)

/-- The outside mask array read by `checkExtension` from a sorted triple. -/
def outsideTripleRows (triple : Mask 7 × Mask 7 × Mask 7) (i : Fin 3) : Mask 7 :=
  if i.val = 0 then triple.1 else if i.val = 1 then triple.2.1 else triple.2.2

theorem outsideTripleRows_of_rows (B : Fin 3 → Mask 7) :
    outsideTripleRows (B 0, B 1, B 2) = B := by
  funext i
  fin_cases i <;> rfl

def checkExtension (A : Fin 7 → Mask 7) (triple : Mask 7 × Mask 7 × Mask 7) : Bool :=
  (List.range 8).all fun code =>
    deletionOK (fullRows A (outsideTripleRows triple) (rowsOfCode (BitVec.ofNat 3 code)))

def checkOrderTenRange (start length : ℕ) : Bool :=
  (List.range' start length).all fun code =>
    let A := rowsOfCode (t := 7) (BitVec.ofNat 21 code)
    !basisOK A || (outsideTriples A).all (checkExtension A)


theorem rowsOfCode_bit {t : ℕ} (code : Mask (edgeCount t)) (i j : Fin t) :
    (rowsOfCode code i).getLsbD j =
      (if i < j then code.getLsbD (edgeCount j + i)
       else if j < i then code.getLsbD (edgeCount i + j) else false) := by
  rw [rowsOfCode, encode_bit]

private theorem tightFold_bit {w : ℕ} (pairs : List (Mask w)) (m acc : Mask w)
    (i : ℕ) (hm : m ∈ pairs) (hw : weight m = 4) (hb : m.getLsbD i = true) :
    (pairs.foldl (fun a p => if weight p = 4 then a ||| p else a) acc).getLsbD i = true := by
  have persist (xs : List (Mask w)) (a : Mask w) (ha : a.getLsbD i = true) :
      (xs.foldl (fun a p => if weight p = 4 then a ||| p else a) a).getLsbD i = true := by
    induction xs generalizing a with
    | nil => exact ha
    | cons p ps ih =>
      apply ih
      change (if weight p = 4 then a ||| p else a).getLsbD i = true
      split
      · rw [BitVec.getLsbD_or, ha]
        rfl
      · exact ha
  induction pairs generalizing acc with
  | nil => simp at hm
  | cons p ps ih =>
    rcases List.mem_cons.mp hm with rfl | hmem
    · change (ps.foldl _ (if weight m = 4 then acc ||| m else acc)).getLsbD i = true
      rw [ite_eq_left hw]
      apply persist
      rw [BitVec.getLsbD_or, hb, Bool.or_true]
    · exact ih _ hmem

theorem bit_outside_tightUnion {w : ℕ} {pairs : List (Mask w)}
    (h : tightUnion pairs ≠ BitVec.allOnes w) :
    ∃ i : Fin w, ∀ m ∈ pairs, weight m = 4 → m.getLsbD i = false := by
  by_contra! hn
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨m, hm, hw, hb⟩ := hn ⟨i, hi⟩
  rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
  exact tightFold_bit _ _ _ _ hm hw (Bool.eq_true_of_not_eq_false hb)

theorem oldJoinMask_mem (R : Fin 10 → Mask 10) {i j : Fin 10} (h : i < j) :
    oldJoinMask R i j ∈ joinPairMasks R := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  exact ⟨i, List.mem_finRange _, List.mem_map.mpr
    ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩, rfl⟩⟩

theorem newJoinMask_mem (R : Fin 10 → Mask 10) (i : Fin 10) :
    newJoinMask R i ∈ joinPairMasks R :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩)

theorem checkOrderTenRange_sound {start length code : ℕ}
    (h : checkOrderTenRange start length = true) (hlo : start ≤ code)
    (hhi : code < start + length)
    {A : Fin 7 → Mask 7} (hA : rowsOfCode (t := 7) (BitVec.ofNat 21 code) = A)
    (hvalid : basisCompatible A) {triple : Mask 7 × Mask 7 × Mask 7}
    (htriple : triple ∈ outsideTriples A) : checkExtension A triple = true := by
  have hm : code ∈ List.range' start length := List.mem_range'.mpr (show ∃ i < length, code = start + 1 * i from
    ⟨code - start, by omega, by omega⟩)
  have hcode := List.all_eq_true.mp h code hm
  change (!basisOK (rowsOfCode (t := 7) (BitVec.ofNat 21 code)) ||
    (outsideTriples (rowsOfCode (t := 7) (BitVec.ofNat 21 code))).all
      (checkExtension (rowsOfCode (t := 7) (BitVec.ofNat 21 code)))) = true at hcode
  rw [hA, (basisOK_iff _).mpr hvalid, Bool.not_true, Bool.false_or] at hcode
  exact List.all_eq_true.mp hcode triple htriple

section GraphBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

private def joinLabel (e : Fin 10 ≃ V) : Fin 11 → Option V :=
  Fin.lastCases none (fun i => some (e i))

omit [Fintype V] [DecidableEq V] in
private theorem joinLabel_bijective (e : Fin 10 ≃ V) : Function.Bijective (joinLabel e) := by
  constructor
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [joinLabel, Fin.lastCases_last, Fin.lastCases_castSucc, Option.some.injEq,
        e.injective.eq_iff, Fin.castSucc_inj] <;>
      first | exact id | intro h; cases h
  · intro x
    cases x with
    | none => exact ⟨Fin.last 10, Fin.lastCases_last⟩
    | some x => exact ⟨(e.symm x).castSucc, by simp [joinLabel]⟩

private noncomputable def joinLabels (e : Fin 10 ≃ V) : Fin 11 ≃ (Finset.univ : Finset (Option V)) :=
  (Equiv.ofBijective (joinLabel e) (joinLabel_bijective e)).trans
    { toFun := fun x => ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq V] in
private theorem joinLabels_cast (e : Fin 10 ≃ V) (i : Fin 10) :
    ((joinLabels e) i.castSucc).val = some (e i)  := by
  change joinLabel e i.castSucc = _
  exact Fin.lastCases_castSucc i

omit [DecidableEq V] in
private theorem joinLabels_last (e : Fin 10 ≃ V) :
    ((joinLabels e) (Fin.last 10)).val = none  := by
  change joinLabel e (Fin.last 10) = _
  exact Fin.lastCases_last

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem join_adj_some_some (x y : V) :
    (joinOne H).Adj (some x) (some y) ↔ H.Adj x y := by
  simp [joinOne, D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin.completeJoin,
    completeBipartiteGraph]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
private theorem join_adj_none_some (x : V) : (joinOne H).Adj none (some x) := by
  simp [joinOne, D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin.completeJoin,
    completeBipartiteGraph]

def fullGraphRows (e : Fin 10 ≃ V) (i : Fin 10) : Mask 10 :=
  encode fun j => decide (H.Adj (e j) (e i))

private theorem oldJoinMask_eq_pairMask (e : Fin 10 ≃ V) (i j : Fin 10) :
    oldJoinMask (fullGraphRows H e) i j = pairMask (joinOne H) (joinLabels e) (some (e i)) (some (e j)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let v : Fin 11 := ⟨k, hk⟩
  change (oldJoinMask (fullGraphRows H e) i j).getLsbD v = (pairMask (joinOne H) (joinLabels e) _ _).getLsbD v
  induction v using Fin.lastCases with
  | last =>
    change (oldJoinMask (fullGraphRows H e) i j).getLsbD 10 = _
    simp only [oldJoinMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge _ _ (le_refl 10),
      Bool.and_false, pairMask, encode_bit, joinLabels_last, join_adj_none_some]
    simp
  | cast l =>
    change (oldJoinMask (fullGraphRows H e) i j).getLsbD l.castSucc = _
    rw [pairMask, encode_bit, joinLabels_cast]
    simp only [oldJoinMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      Fin.val_castSucc, fullGraphRows, encode_bit, singleton_bit,
      join_adj_some_some, Option.some.injEq, e.injective.eq_iff]
    have hl : l.val < 11 := by omega
    rw [decide_eq_true hl, Bool.true_and]
    by_cases hi : i = l <;> by_cases hj : j = l <;>
      by_cases ha : H.Adj (e l) (e i) <;> by_cases hb : H.Adj (e l) (e j) <;>
      simp [hi, hj, ha, hb, eq_comm (a := l)]

private theorem newJoinMask_eq_pairMask (e : Fin 10 ≃ V) (i : Fin 10) :
    newJoinMask (fullGraphRows H e) i = pairMask (joinOne H) (joinLabels e) none (some (e i)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let v : Fin 11 := ⟨k, hk⟩
  change (newJoinMask (fullGraphRows H e) i).getLsbD v =
    (pairMask (joinOne H) (joinLabels e) none (some (e i))).getLsbD v
  induction v using Fin.lastCases with
  | last =>
    rw [pairMask, encode_bit, joinLabels_last]
    change (newJoinMask (fullGraphRows H e) i).getLsbD 10 = _
    rw [newJoinMask, BitVec.getLsbD_append]
    simp
  | cast l =>
    rw [pairMask, encode_bit, joinLabels_cast]
    have hadj := (joinOne H).adj_symm (join_adj_none_some H (e l))
    simp only [newJoinMask, BitVec.getLsbD_append, Fin.val_castSucc, ite_eq_left l.isLt,
      BitVec.getLsbD_not, fullGraphRows, encode_bit, decide_eq_true l.isLt, Bool.true_and,
      Option.some_ne_none, false_or, Option.some.injEq, e.injective.eq_iff, hadj,
      true_iff, join_adj_some_some]
    by_cases he : l = i
    · subst l
      simp
    · simp [he]

private theorem pairMask_covers_join (e : Fin 10 ≃ V) {x y : Option V} (hxy : x ≠ y) :
    pairMask (joinOne H) (joinLabels e) x y ∈ joinPairMasks (fullGraphRows H e) ∨
    pairMask (joinOne H) (joinLabels e) y x ∈ joinPairMasks (fullGraphRows H e) := by
  cases x with
  | none =>
    cases y with
    | none => exact (hxy rfl).elim
    | some y =>
      obtain ⟨j, rfl⟩ := e.surjective y
      exact Or.inl (newJoinMask_eq_pairMask H e j ▸ newJoinMask_mem _ j)
  | some x =>
    obtain ⟨i, rfl⟩ := e.surjective x
    cases y with
    | none => exact Or.inr (newJoinMask_eq_pairMask H e i ▸ newJoinMask_mem _ i)
    | some y =>
      obtain ⟨j, rfl⟩ := e.surjective y
      have hn : i ≠ j := fun h => hxy (by rw [h])
      rcases lt_or_gt_of_ne hn with hij | hji
      · exact Or.inl (oldJoinMask_eq_pairMask H e i j ▸ oldJoinMask_mem _ hij)
      · exact Or.inr (oldJoinMask_eq_pairMask H e j i ▸ oldJoinMask_mem _ hji)

private theorem joinPairMasks_feasible (e : Fin 10 ≃ V)
    (h : Generator (joinOne H) 4 Finset.univ) :
    (joinPairMasks (fullGraphRows H e)).all (fun m => 4 ≤ weight m) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  simp only [joinPairMasks, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
  rcases hm with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
  · have hne : some (e i) ≠ some (e j) := fun he => hij.ne (e.injective (Option.some.inj he))
    rw [oldJoinMask_eq_pairMask, pairMask_weight _ _ hne]
    exact decide_eq_true (h _ _ hne)
  · have hne : (none : Option V) ≠ some (e i) := by simp
    rw [newJoinMask_eq_pairMask, pairMask_weight _ _ hne]
    exact decide_eq_true (h _ _ hne)

/-- Soundness of the deletion test for any labelled graph of order ten. -/
theorem deletionOK_sound (e : Fin 10 ≃ V) (h : Generator (joinOne H) 4 Finset.univ)
    (hcheck : deletionOK (fullGraphRows H e) = true) :
    ∃ v : Option V, Generator (joinOne H) 4 (Finset.univ.erase v) := by
  change (!(joinPairMasks (fullGraphRows H e)).all (fun m => 4 ≤ weight m) ||
    decide (tightUnion (joinPairMasks (fullGraphRows H e)) ≠ BitVec.allOnes 11)) = true at hcheck
  rw [joinPairMasks_feasible H e h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcheck
  obtain ⟨i, hi⟩ := bit_outside_tightUnion hcheck
  let v := (joinLabels e i).val
  refine ⟨v, safe_single_deletion (joinOne H) h ?_⟩
  intro x y hxy hc hv
  obtain ⟨_, hv⟩ := Finset.mem_filter.mp hv
  have blocked {a b : Option V} (hab : a ≠ b)
      (hm : pairMask (joinOne H) (joinLabels e) a b ∈ joinPairMasks (fullGraphRows H e))
      (hcard : (distinguishers (joinOne H) Finset.univ a b).card = 4)
      (hd : adjDistance (joinOne H) v a ≠ adjDistance (joinOne H) v b) : False := by
    have hb := hi _ hm ((pairMask_weight _ _ hab).trans hcard)
    have he := (pairMask_bit_iff (joinOne H) (joinLabels e) hab i).mpr hd
    change (pairMask (joinOne H) (joinLabels e) a b).getLsbD i = true at he
    rw [hb] at he
    contradiction
  rcases pairMask_covers_join H e hxy with hm | hm
  · exact blocked hxy hm hc hv
  · have hsymm : distinguishers (joinOne H) Finset.univ y x =
        distinguishers (joinOne H) Finset.univ x y := by
      ext z
      simp [distinguishers, ne_comm]
    exact blocked hxy.symm hm (congrArg Finset.card hsymm |>.trans hc) hv.symm

end GraphBridge
end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.ExactFour
