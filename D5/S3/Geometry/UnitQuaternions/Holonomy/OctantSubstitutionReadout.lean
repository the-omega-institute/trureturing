/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/OctantSubstitutionReadout
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/OctantSubstitutionReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One unmarked substitution requires exactly seven adaptive readings of the proper cube rotation. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.OctantAdaptiveReadout
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Init.Data.Nat.Power2.Bitwise

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.OctantSubstitutionReadout

open D5.S3.Geometry.UnitQuaternions.Holonomy.OctantAdaptiveReadout

abbrev Hidden := Fin 24
abbrev Mask := BitVec 24
abbrev Position := Mask × Mask

def member (a : Mask) (i : Hidden) : Bool := a.getLsbD i.val

def compatible (s : Position) (i : Hidden) : Bool := member (s.1 ||| s.2) i

def isolated (s : Position) : Bool :=
  decide ((Finset.univ.filter (fun i : Hidden => compatible s i = true)).card ≤ 1)

def emptyPosition : Position := (~~~0,0)

def next (s : Position) (matching : Mask) : Position :=
  (s.1 &&& matching, (s.2 &&& matching) ||| (s.1 &&& ~~~matching))

def below (s t : Position) : Prop :=
  (∀ i, member s.1 i = true → member t.1 i = true) ∧
  (∀ i, member s.2 i = true → member t.2 i = true)

def belowCheck (s t : Position) : Bool :=
  (s.1 &&& t.1 == s.1) && (s.2 &&& t.2 == s.2)

private theorem member_and (a b : Mask) (i : Hidden) :
    member (a &&& b) i = (member a i && member b i) := by
  simp [member]

private theorem member_or (a b : Mask) (i : Hidden) :
    member (a ||| b) i = (member a i || member b i) := by
  simp [member]

private theorem member_complement (a : Mask) (i : Hidden) :
    member (~~~a) i = !member a i := by
  simp [member, i.isLt]

private theorem belowCheck_sound {s t : Position} (h : belowCheck s t) : below s t := by
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp h
  have force (a b : Mask) (equal : a &&& b = a) (i : Hidden) (present : member a i = true) :
      member b i = true := by
    have atBit := congrArg (fun mask => member mask i) equal
    simpa only [member_and, present, Bool.true_and] using atBit
  exact ⟨force _ _ (beq_iff_eq.mp first), force _ _ (beq_iff_eq.mp second)⟩

private theorem stepBelow {s t : Position} (h : below s t) (m : Mask) :
    below (next s m) (next t m) := by
  rcases h with ⟨h₁,h₂⟩
  constructor
  · intro i hi
    simp only [next, member_and, Bool.and_eq_true_iff] at hi ⊢
    exact ⟨h₁ i hi.1, hi.2⟩
  · intro i hi
    simp only [next, member_and, member_or, Bool.and_eq_true_iff, Bool.or_eq_true_iff] at hi ⊢
    exact hi.elim (fun h => Or.inl ⟨h₂ i h.1,h.2⟩) (fun h => Or.inr ⟨h₁ i h.1,h.2⟩)

private theorem isolatedBelow {s t : Position} (h : below s t) (done : isolated t) :
    isolated s := by
  simp only [isolated, decide_eq_true_eq] at done ⊢
  apply (Finset.card_le_card ?_).trans done
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, compatible, member_or,
    Bool.or_eq_true_iff] at hi ⊢
  exact hi.elim (Or.inl ∘ h.1 i) (Or.inr ∘ h.2 i)

abbrev Instrument (width : Nat) := Hidden → Fin width → Mask

def wins {width : Nat} (table : Instrument width) : Nat → Position → Prop
  | 0, s => isolated s = true
  | depth + 1, s => isolated s = true ∨
      ∃ r : Hidden, ∀ c : Fin width, wins table depth (next s (table r c))

private theorem winsBelow {width : Nat} (table : Instrument width) (depth : Nat)
    {s t : Position} (h : below s t) (ht : wins table depth t) : wins table depth s := by
  induction depth generalizing s t with
  | zero => exact isolatedBelow h ht
  | succ depth ih =>
    rcases ht with done | ⟨r, branch⟩
    · exact Or.inl (isolatedBelow h done)
    · exact Or.inr ⟨r, fun c => ih (stepBelow h _) (branch c)⟩

private theorem notLast {width : Nat} (table : Instrument width) (s : Position)
    (h : isolated s = false)
    (counter : ∀ r : Hidden, ∃ c : Fin width, isolated (next s (table r c)) = false) :
    ¬ wins table 1 s := by
  rintro (done | ⟨r, works⟩)
  · simp [h] at done
  · obtain ⟨c, fails⟩ := counter r
    have success := works c
    change isolated (next s (table r c)) = true at success
    simp [fails] at success

private theorem loseBranch {width : Nat} {table : Instrument width} {depth : Nat} {s : Position}
    (h : isolated s = false)
    (counter : ∀ r : Hidden, ∃ (c : Fin width) (sub : Position),
      belowCheck sub (next s (table r c)) = true ∧ ¬ wins table depth sub) :
    ¬ wins table (depth + 1) s := by
  rintro (done | ⟨r, works⟩)
  · simp [h] at done
  · obtain ⟨c, sub, belowOnBranch, fails⟩ := counter r
    exact fails (winsBelow table depth (belowCheck_sound belowOnBranch) (works c))

def rotation (i : Hidden) : DiagonalRotation := rotations[i.val]?.getD identity

def traceSymbols : Fin 4 → Int := fun i => ([3,-1,0,1] : List Int)[i.val]?.getD 0

def fullSymbols : Fin 5 → RotationClass :=
  fun i => rotationClasses[i.val]?.getD .id

def makeTable {width : Nat} {T : Type} [DecidableEq T]
    (read : RotationClass → T) (symbols : Fin width → T) : Instrument width :=
  fun r c => (BitVec.ofBoolListLE ((List.finRange 24).map fun i =>
    decide (read (rotationClass (compose (rotation r) (rotation i))) = symbols c))).setWidth 24

private theorem makeTable_member {width : Nat} {T : Type} [DecidableEq T]
    (read : RotationClass → T) (symbols : Fin width → T) (r i : Hidden) (c : Fin width) :
    member (makeTable read symbols r c) i =
      decide (read (rotationClass (compose (rotation r) (rotation i))) = symbols c) := by
  have idx : i.val < (List.finRange 24).length := by simp
  simp only [member, makeTable, BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem idx, List.getElem_finRange,
    Option.map_some, Option.getD_some]
  rfl

def fullTable : Instrument 5 := makeTable id fullSymbols

def traceTable : Instrument 4 := makeTable trace traceSymbols

private theorem isolatedWins {width : Nat} {table : Instrument width} (depth : Nat) {s : Position}
    (h : isolated s = true) : wins table depth s := by
  cases depth
  · exact h
  · exact Or.inl h

def checkWin {width : Nat} (table : Instrument width) (prev : List Position) (s : Position)
    (reference : Hidden) : Bool :=
  (List.finRange width).all fun c =>
    let advanced := next s (table reference c)
    isolated advanced || prev.contains advanced

private theorem checkWin_sound {width : Nat} {table : Instrument width} {prev : List Position}
    {reference : Hidden} {s : Position} {depth : Nat}
    (prior : ∀ t ∈ prev, wins table depth t) (valid : checkWin table prev s reference = true) :
    wins table (depth+1) s := by
  apply Or.inr
  refine ⟨reference,?_⟩
  intro symbol
  have found := List.all_eq_true.mp valid symbol (List.mem_finRange symbol)
  rcases Bool.or_eq_true_iff.mp found with solved | cached
  · exact isolatedWins depth solved
  · exact prior _ (List.contains_iff_mem.mp cached)

private theorem checkWinLayer_sound {width : Nat} {table : Instrument width}
    {prev : List Position} {plans : List (Position × Hidden)} {depth : Nat}
    (prior : ∀ t ∈ prev, wins table depth t)
    (valid : plans.all (fun plan => checkWin table prev plan.1 plan.2) = true) :
    ∀ t ∈ plans.map Prod.fst, wins table (depth+1) t := by
  intro t membership
  obtain ⟨⟨position,reference⟩, selected, rfl⟩ := List.mem_map.mp membership
  exact checkWin_sound prior (List.all_eq_true.mp valid _ selected)


private def traceRows : List (List Mask) :=
  [[1, 10567910, 1612056, 4597248], [2, 5406937, 2385444, 8984832], [4, 10499353, 4604514, 1673344], [16, 951590, 9509001, 6316608], [8, 5257766, 9011601, 2507840], [32, 870937, 6431814, 9474432], [64, 4856195, 2385444, 9535512], [128, 8726083, 1612056, 6438948], [4096, 1468492, 9011601, 6293026], [262144, 9982640, 6431814, 100617], [8192, 2725004, 4604514, 9439505], [524288, 6594928, 9509001, 148998], [256, 4769364, 9509001, 2498594], [1024, 3221908, 4604514, 8949769], [16384, 1413921, 6431814, 8915096], [1048576, 6577162, 9011601, 139876], [65536, 12739745, 1612056, 2359878], [4194304, 10158410, 2385444, 39057], [512, 8702376, 6431814, 1642513], [2048, 3282536, 9011601, 4481030], [32768, 2777874, 9509001, 4457572], [2097152, 10005509, 4604514, 70040], [131072, 12687442, 2385444, 1573257], [8388608, 6750853, 1612056, 25698]]

private def traceFast : Instrument 4 :=
  fun r c => ((traceRows[r.val]?.getD [])[c.val]?).getD 0

private theorem traceFast_eq : traceFast = traceTable := by
  have checked : ∀ r c, traceFast r c = traceTable r c := by decide +kernel
  exact funext fun r => funext fun c => checked r c

private def tracePlan1 : List (Position × Hidden) :=
  [((0, 24), 3), ((0, 36), 2), ((0, 192), 2), ((0, 194), 3), ((0, 196), 2), ((0, 264), 1), ((0, 1056), 0), ((0, 4112), 1), ((0, 4352), 3), ((0, 6400), 8), ((0, 8704), 2), ((0, 9216), 3), ((0, 16388), 2), ((0, 16416), 3), ((0, 16418), 5), ((0, 16480), 5), ((0, 25088), 14), ((0, 32776), 2), ((0, 33032), 12), ((0, 35072), 12), ((0, 65664), 1), ((0, 262148), 0), ((0, 262656), 3), ((0, 263168), 2), ((0, 263680), 9), ((0, 270336), 2), ((0, 271360), 10), ((0, 278532), 9), ((0, 526336), 3), ((0, 528384), 2), ((0, 528640), 11), ((0, 1048592), 2), ((0, 1052688), 8), ((0, 1081344), 3), ((0, 1083392), 15), ((0, 1574912), 15), ((0, 1605632), 11), ((0, 2097184), 2), ((0, 2098208), 13), ((0, 2098688), 13), ((0, 2113536), 2), ((0, 2114048), 14), ((0, 2121728), 10), ((0, 4325376), 3), ((0, 8454144), 2), ((0, 8454146), 2), ((0, 10485760), 1), ((0, 10485952), 6)]
private theorem tracePlan1_wins : ∀ s ∈ tracePlan1.map Prod.fst, wins traceFast 1 s := by
  exact checkWinLayer_sound (prev := []) (depth := 0) (by simp) (by decide +kernel)

private def tracePlan2 : List (Position × Hidden) :=
  [((0, 24), 0), ((0, 36), 0), ((0, 192), 0), ((0, 194), 0), ((0, 196), 0), ((0, 4352), 0), ((0, 8704), 0), ((0, 263168), 0), ((0, 271872), 2), ((0, 526336), 0), ((0, 530688), 2), ((0, 1081344), 0), ((0, 1081368), 2), ((0, 2113536), 0), ((0, 2113572), 2), ((0, 2113574), 2), ((0, 2113764), 2), ((0, 4325376), 0), ((0, 8454144), 0), ((0, 8454146), 0), ((0, 8454336), 1), ((0, 10485952), 0), ((0, 10567716), 2), ((4, 278560), 5), ((8, 33040), 3), ((16, 1052680), 4), ((32, 2098180), 2), ((64, 16546), 6), ((128, 65600), 5), ((256, 6152), 4), ((512, 2106368), 10), ((1024, 262688), 5), ((2048, 557312), 11), ((4096, 524560), 3), ((8192, 279040), 9), ((16384, 2105348), 2), ((32768, 1050632), 4), ((65536, 8388608), 2), ((131072, 4194304), 3), ((262144, 9220), 2), ((524288, 1054720), 8), ((1048576, 557072), 3), ((2097152, 16928), 5), ((4194304, 131072), 3), ((8388608, 65536), 2)]
private theorem tracePlan2_wins : ∀ s ∈ tracePlan2.map Prod.fst, wins traceFast 2 s := by
  exact checkWinLayer_sound tracePlan1_wins (by decide +kernel)

private def tracePlan3 : List (Position × Hidden) :=
  [((0, 192), 0), ((0, 271872), 0), ((0, 530688), 0), ((0, 1081368), 0), ((0, 1612056), 1), ((0, 2113572), 0), ((0, 2113574), 0), ((0, 2113764), 0), ((0, 4325376), 0), ((0, 4597248), 1), ((0, 8454144), 0), ((0, 8454146), 0), ((0, 8454336), 0), ((0, 10567716), 0), ((0, 10567910), 1), ((2, 10567908), 1), ((24, 1085696), 9), ((36, 2376704), 8), ((192, 10567718), 2), ((4352, 526360), 9), ((8704, 2376704), 8), ((263168, 8740), 8), ((526336, 1085696), 9), ((1081344, 526360), 9), ((2113536, 8740), 8), ((4325376, 0), 3), ((8454144, 0), 2)]
private theorem tracePlan3_wins : ∀ s ∈ tracePlan3.map Prod.fst, wins traceFast 3 s := by
  exact checkWinLayer_sound tracePlan2_wins (by decide +kernel)

private def tracePlan4 : List (Position × Hidden) :=
  [((0, 193), 0), ((0, 271872), 0), ((0, 530688), 0), ((0, 1081560), 0), ((0, 1612056), 0), ((0, 2113574), 0), ((0, 2113764), 0), ((0, 4325377), 0), ((0, 4325568), 0), ((0, 4597248), 0), ((0, 5406744), 0), ((0, 8454144), 0), ((0, 8984832), 0), ((0, 10567716), 0), ((0, 10567910), 0), ((2, 10567908), 0), ((192, 10567718), 0), ((271872, 2113572), 3), ((530688, 1081368), 2), ((1081368, 530688), 2), ((2113572, 271872), 3), ((4325376, 271872), 1), ((8454144, 2113766), 1)]
private theorem tracePlan4_wins : ∀ s ∈ tracePlan4.map Prod.fst, wins traceFast 4 s := by
  exact checkWinLayer_sound tracePlan3_wins (by decide +kernel)

private def tracePlan5 : List (Position × Hidden) :=
  [((0, 1612057), 0), ((0, 4597249), 0), ((0, 4597250), 0), ((0, 6209304), 0), ((0, 10567911), 0), ((0, 12179966), 0), ((0, 13582080), 0), ((2, 10567908), 0), ((192, 15974463), 0), ((271872, 6438948), 1), ((1612056, 0), 1), ((2113572, 8726210), 1), ((4325376, 1353433), 0), ((8454144, 2644454), 0)]
private theorem tracePlan5_wins : ∀ s ∈ tracePlan5.map Prod.fst, wins traceFast 5 s := by
  exact checkWinLayer_sound tracePlan4_wins (by decide +kernel)

private def tracePlan6 : List (Position × Hidden) :=
  [((1, 16777214), 0), ((1612056, 15165159), 0), ((4597248, 12179967), 1), ((10567910, 6209305), 1)]
private theorem tracePlan6_wins : ∀ s ∈ tracePlan6.map Prod.fst, wins traceFast 6 s := by
  exact checkWinLayer_sound tracePlan5_wins (by decide +kernel)


private theorem trace_seven_queries : wins traceTable 7 emptyPosition := by
  rw [← traceFast_eq]
  refine Or.inr ⟨0, fun c => tracePlan6_wins _ (?_)⟩
  exact (show ∀ c : Fin 4, next emptyPosition (traceFast 0 c) ∈ tracePlan6.map Prod.fst by
    decide +kernel) c



private def compatibleSet (s : Position) : Finset Hidden :=
  Finset.univ.filter (fun i => compatible s i = true)

private def aligned (state : Equiv.Perm Hidden) (s t : Position) : Prop :=
  ∀ i, member s.1 i = member t.1 (state i) ∧ member s.2 i = member t.2 (state i)

private theorem aligned_isolated {state : Equiv.Perm Hidden} {s t : Position}
    (relationship : aligned state s t) : isolated s = isolated t := by
  have size : (compatibleSet s).card = (compatibleSet t).card :=
    Finset.card_bijective state state.bijective (fun i => by
      simp only [compatibleSet, Finset.mem_filter, Finset.mem_univ, true_and]
      change (member (s.1 ||| s.2) i = true) ↔ (member (t.1 ||| t.2) (state i) = true)
      simp only [member_or]
      rw [(relationship i).1, (relationship i).2])
  change decide ((compatibleSet s).card ≤ 1) = decide ((compatibleSet t).card ≤ 1)
  rw [size]

private theorem aligned_step {state : Equiv.Perm Hidden} {s t : Position}
    (relationship : aligned state s t) {u v : Mask}
    (readings : ∀ i, member u i = member v (state i)) :
    aligned state (next s u) (next t v) := by
  intro i
  simp only [next, member_or, member_and, member_complement]
  rw [(relationship i).1, (relationship i).2, readings i]
  exact ⟨rfl,rfl⟩

private theorem wins_transport {width : Nat} {table : Instrument width}
    (state : Equiv.Perm Hidden) (references : Hidden → Hidden)
    (invariant : ∀ r c i, member (table r c) i = member (table (references r) c) (state i))
    (depth : Nat) {s t : Position} (relationship : aligned state s t)
    (won : wins table depth s) : wins table depth t := by
  induction depth generalizing s t with
  | zero =>
    change isolated s = true at won
    change isolated t = true
    exact (aligned_isolated relationship).symm.trans won
  | succ depth ih =>
    rcases won with done | ⟨r,continuation⟩
    · exact Or.inl ((aligned_isolated relationship).symm.trans done)
    · exact Or.inr ⟨references r, fun c =>
        ih (aligned_step relationship (invariant r c)) (continuation c)⟩

private def product (r i : Hidden) : Hidden :=
  Fin.ofNat 24 (rotations.idxOf (compose (rotation r) (rotation i)))

private def inverseIndex (r : Hidden) : Hidden :=
  Fin.ofNat 24 (rotations.idxOf (inverse (rotation r)))

private theorem productRotation : ∀ r i, rotation (product r i) = compose (rotation r) (rotation i) := by
  decide +kernel

private theorem leftInverses : ∀ r i, product (inverseIndex r) (product r i) = i ∧
    product r (product (inverseIndex r) i) = i := by
  decide +kernel

private def stateShift (q : Hidden) : Equiv.Perm Hidden where
  toFun := product q
  invFun := product (inverseIndex q)
  left_inv i := (leftInverses q i).1
  right_inv i := (leftInverses q i).2

private def refShift (q r : Hidden) : Hidden := product r (inverseIndex q)

private theorem assoc_rotation (a b c : DiagonalRotation) (hb : b.length = 4) :
    compose a (compose b c) = compose (compose a b) c := by
  simp only [compose, List.map_map]
  apply List.map_congr_left
  intro i _
  have hi : i.val < b.length := by rw [hb]; exact i.isLt
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private theorem rotationLength : ∀ i, (rotation i).length = 4 := by decide +kernel

private theorem productAssoc (a b c : Hidden) :
    product a (product b c) = product (product a b) c := by
  unfold product at *
  have eq := assoc_rotation (rotation a) (rotation b) (rotation c) (rotationLength b)
  change Fin.ofNat 24 (rotations.idxOf (compose (rotation a) (rotation (product b c)))) =
    Fin.ofNat 24 (rotations.idxOf (compose (rotation (product a b)) (rotation c)))
  rw [productRotation, productRotation, eq]

private theorem invariant_product (q r i : Hidden) :
    product (refShift q r) (stateShift q i) = product r i := by
  change product (product r (inverseIndex q)) (product q i) = product r i
  rw [← productAssoc, (leftInverses q i).1]

private theorem shifted_invariant (q : Hidden) :
    ∀ r c i, member (fullTable r c) i = member (fullTable (refShift q r) c) (stateShift q i) := by
  intro r c i
  simp only [fullTable, makeTable_member, id_eq, ← productRotation, invariant_product]

private theorem identity_product : ∀ i, product 0 i = i := by decide +kernel

private theorem first_obs (q : Hidden) :
    ∀ c i, member (fullTable q c) i = member (fullTable 0 c) (stateShift q i) := by
  intro c i
  change member (fullTable q c) i = member (fullTable 0 c) (product q i)
  simp only [fullTable, makeTable_member, id_eq, ← productRotation, identity_product]

private theorem initial_aligned (q : Hidden) : aligned (stateShift q) emptyPosition emptyPosition := by
  intro i
  change member (~~~0) i = member (~~~0) (stateShift q i) ∧
    member 0 i = member 0 (stateShift q i)
  rw [member_complement, member_complement]
  simp [member]

private theorem reduce_first_query (q : Hidden) (d : Nat) (c : Fin 5)
    (strategy : wins fullTable d (next emptyPosition (fullTable q c))) :
    wins fullTable d (next emptyPosition (fullTable 0 c)) :=
  wins_transport (stateShift q) (refShift q) (shifted_invariant q) d
    (aligned_step (initial_aligned q) (first_obs q c)) strategy

private def quickIsolated (s : Position) : Bool :=
  let both := s.1 ||| s.2
  (both &&& (both - 1)) == 0

private theorem mask_zero_or_power (a : Mask) :
    a &&& (a - 1) = 0 ↔ a.toNat = 0 ∨ a.toNat.isPowerOfTwo := by
  by_cases hz : a.toNat = 0
  · have : a = 0 := BitVec.eq_of_toNat_eq hz
    simp [this]
  have one_le : (1 : Mask) ≤ a := by
    change 1 ≤ a.toNat
    omega
  have asNat : (a &&& (a - 1)).toNat = a.toNat &&& (a.toNat - 1) := by
    rw [BitVec.toNat_and, BitVec.toNat_sub_of_le one_le]
    rfl
  constructor
  · intro zero
    have toNatZero := congrArg BitVec.toNat zero
    rw [asNat] at toNatZero
    exact Or.inr ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mp toNatZero)
  · rintro (zero | power)
    · exact False.elim (hz zero)
    · apply BitVec.eq_of_toNat_eq
      rw [asNat]
      exact (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hz).mpr power

private theorem isolated_iff_unique (s : Position) :
    isolated s = true ↔ ∀ i j, compatible s i = true → compatible s j = true → i = j := by
  rw [isolated, decide_eq_true_eq, Finset.card_le_one]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

private theorem quickIsolated_eq (s : Position) : quickIsolated s = isolated s := by
  apply Bool.eq_iff_iff.mpr
  change ((s.1 ||| s.2) &&& ((s.1 ||| s.2) - 1) == 0) = true ↔ isolated s = true
  rw [beq_iff_eq, mask_zero_or_power, isolated_iff_unique]
  let a := s.1 ||| s.2
  change (a.toNat = 0 ∨ a.toNat.isPowerOfTwo) ↔
    ∀ i j : Hidden, member a i = true → member a j = true → i = j
  constructor
  · intro h i j hi hj
    rcases h with zero | ⟨n, hn⟩
    · change a.toNat.testBit i.val = true at hi
      simp [zero] at hi
    · change a.toNat.testBit i.val = true at hi
      change a.toNat.testBit j.val = true at hj
      rw [hn, Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
      exact Fin.ext (hi.symm.trans hj)
  · intro unique
    by_cases nonempty : ∃ i : Hidden, member a i = true
    · obtain ⟨i, hi⟩ := nonempty
      refine Or.inr ⟨i.val, Nat.eq_of_testBit_eq fun j => ?_⟩
      rw [Nat.testBit_two_pow]
      by_cases inrange : j < 24
      · let k : Hidden := ⟨j,inrange⟩
        change member a k = decide (i.val = k.val)
        by_cases same : i = k
        · have equal := congrArg Fin.val same
          rw [← same, hi, equal]
          simp
        · have different : i.val ≠ k.val := fun h => same (Fin.ext h)
          have absent : member a k = false := by
            cases read : member a k
            · rfl
            · exact False.elim (same (unique i k hi read))
          simp [absent, different]
      · have difference : i.val ≠ j := fun e => inrange (e ▸ i.isLt)
        change a.getLsbD j = decide (i.val = j)
        rw [BitVec.getLsbD_of_ge a j (by omega)]
        simp [difference]
    · refine Or.inl (Nat.eq_of_testBit_eq fun j => ?_)
      rw [Nat.zero_testBit]
      by_cases inrange : j < 24
      · let k : Hidden := ⟨j,inrange⟩
        change member a k = false
        cases read : member a k
        · rfl
        · exact False.elim (nonempty ⟨k,read⟩)
      · exact BitVec.getLsbD_of_ge a j (by omega)

private def checkLoseLast {width : Nat} (table : Instrument width) (s : Position) : Bool :=
  !quickIsolated s && (List.finRange 24).all (fun r => (List.finRange width).any fun c =>
    !quickIsolated (next s (table r c)))

private theorem checkLoseLast_sound {width : Nat} {table : Instrument width} {s : Position}
    (h : checkLoseLast table s = true) : ¬ wins table 1 s := by
  obtain ⟨unfinished, reply⟩ := Bool.and_eq_true_iff.mp h
  apply notLast table s (by simpa [quickIsolated_eq] using unfinished)
  intro r
  obtain ⟨c,_,bad⟩ := List.any_eq_true.mp (List.all_eq_true.mp reply r (List.mem_finRange r))
  exact ⟨c, by simpa [quickIsolated_eq] using bad⟩

private abbrev Answers (width : Nat) := List (Fin width × Position)

private def checkLose {width : Nat} (table : Instrument width) (known : Position → Bool)
    (s : Position) (answers : Answers width) : Bool :=
  !quickIsolated s && (List.finRange 24).all fun r => match answers[r.val]? with
    | none => false
    | some (c, witness) => belowCheck witness (next s (table r c)) && known witness

private theorem checkLose_sound {width : Nat} {table : Instrument width} {known : Position → Bool}
    {depth : Nat} {s : Position} {answers : Answers width}
    (prior : ∀ t, known t = true → ¬ wins table depth t)
    (h : checkLose table known s answers = true) : ¬ wins table (depth+1) s := by
  obtain ⟨unfinished, reply⟩ := Bool.and_eq_true_iff.mp h
  apply loseBranch (by simpa [quickIsolated_eq] using unfinished)
  intro r
  have answered := List.all_eq_true.mp reply r (List.mem_finRange r)
  cases found : answers[r.val]? with
  | none => simp [found] at answered
  | some pair =>
    obtain ⟨c, witness⟩ := pair
    rw [found] at answered
    obtain ⟨substate, loss⟩ := Bool.and_eq_true_iff.mp answered
    exact ⟨c, witness, substate, prior witness loss⟩

private theorem checkLoseLayer_sound {width : Nat} {table : Instrument width}
    {known : Position → Bool} {plans : List (Position × Answers width)} {depth : Nat}
    (prior : ∀ t, known t = true → ¬ wins table depth t)
    (valid : plans.all (fun plan => checkLose table known plan.1 plan.2) = true) :
    ∀ t ∈ plans.map Prod.fst, ¬ wins table (depth+1) t := by
  intro t membership
  obtain ⟨⟨position,answers⟩, selected, rfl⟩ := List.mem_map.mp membership
  exact checkLose_sound prior (List.all_eq_true.mp valid _ selected)


private def fullRows : List (List Mask) :=
  [[1, 2113638, 8454272, 1612056, 4597248], [2, 1081497, 4325440, 2385444, 8984832], [4, 8392985, 2106368, 4604514, 1673344], [16, 394278, 557312, 9509001, 6316608], [8, 4203046, 1054720, 9011601, 2507840], [32, 591897, 279040, 6431814, 9474432], [64, 530817, 4325378, 2385444, 9535512], [128, 271938, 8454145, 1612056, 6438948], [4096, 417860, 1050632, 9011601, 6293026], [262144, 9965712, 16928, 6431814, 100617], [8192, 626824, 2098180, 4604514, 9439505], [524288, 6561888, 33040, 9509001, 148998], [256, 4212292, 557072, 9509001, 2498594], [1024, 1116560, 2105348, 4604514, 8949769], [16384, 1151233, 262688, 6431814, 8915096], [1048576, 6571010, 6152, 9011601, 139876], [65536, 4351008, 8388737, 1612056, 2359878], [4194304, 10027272, 131138, 2385444, 39057], [512, 8423816, 278560, 6431814, 1642513], [2048, 2229856, 1052680, 9011601, 4481030], [32768, 2253314, 524560, 9509001, 4457572], [2097152, 9996289, 9220, 4604514, 70040], [131072, 8493072, 4194370, 2385444, 1573257], [8388608, 6685188, 65665, 1612056, 25698]]

private def fullFast : Instrument 5 :=
  fun r c => ((fullRows[r.val]?.getD [])[c.val]?).getD 0

private theorem fullFast_eq : fullFast = fullTable := by
  have checked : ∀ r c, fullFast r c = fullTable r c := by decide +kernel
  exact funext fun r => funext fun c => checked r c

private def fullChunk2_0 : List (Position × Answers 5) :=
  [((0, 25698), [(1, (0, 16482)), (3, (0, 25632)), (3, (0, 16482)), (1, (0, 1058)), (1, (0, 8226)), (3, (0, 9282)), (3, (0, 25632)), (1, (0, 9282)), (1, (0, 24640)), (3, (0, 9282)), (3, (0, 16482)), (1, (0, 8288)), (1, (0, 17472)), (3, (0, 16482)), (3, (0, 9282)), (1, (0, 17410)), (1, (0, 25632)), (3, (0, 25632)), (3, (0, 9282)), (1, (0, 1120)), (1, (0, 24578)), (3, (0, 16482)), (3, (0, 25632)), (4, (0, 24640))]),
   ((0, 2122822), [(1, (0, 2113600)), (3, (0, 2106368)), (2, (0, 2106368)), (4, (0, 2113600)), (4, (0, 2113600)), (3, (0, 2106368)), (3, (0, 2106368)), (1, (0, 9282)), (1, (0, 24640)), (3, (0, 2106368)), (2, (0, 2098180)), (4, (0, 17410)), (1, (0, 17472)), (2, (0, 2105348)), (3, (0, 2106368)), (1, (0, 2113538)), (4, (0, 2097222)), (3, (0, 2106368)), (3, (0, 2106368)), (4, (0, 24578)), (1, (0, 2113538)), (2, (0, 9220)), (3, (0, 2106368)), (4, (0, 24640))]),
   ((0, 2122852), [(1, (0, 2113600)), (3, (0, 2106368)), (2, (0, 2106368)), (4, (0, 2113600)), (4, (0, 2113600)), (3, (0, 2106368)), (3, (0, 2106368)), (4, (0, 2113572)), (1, (0, 24640)), (3, (0, 2106368)), (2, (0, 2098180)), (1, (0, 2097248)), (1, (0, 17472)), (2, (0, 2105348)), (3, (0, 2106368)), (4, (0, 8288)), (1, (0, 25632)), (3, (0, 2106368)), (3, (0, 2106368)), (1, (0, 2097248)), (4, (0, 1120)), (2, (0, 9220)), (3, (0, 2106368)), (4, (0, 24640))]),
   ((0, 2359878), [(1, (0, 2097222)), (3, (0, 2359812)), (3, (0, 262722)), (1, (0, 262150)), (1, (0, 518)), (3, (0, 2097222)), (3, (0, 2359812)), (1, (0, 262722)), (1, (0, 262212)), (3, (0, 2097222)), (3, (0, 262722)), (1, (0, 2359360)), (1, (0, 580)), (3, (0, 262722)), (3, (0, 2097222)), (1, (0, 2359298)), (4, (0, 2359360)), (3, (0, 2359812)), (3, (0, 2097222)), (1, (0, 2097728)), (1, (0, 2097666)), (3, (0, 262722)), (3, (0, 2359812)), (1, (0, 2359812))]),
   ((0, 2376290), [(1, (0, 2113600)), (3, (0, 279040)), (3, (0, 279040)), (4, (0, 2113600)), (4, (0, 2359360)), (2, (0, 279040)), (3, (0, 279040)), (1, (0, 262722)), (4, (0, 2097666)), (2, (0, 16928)), (3, (0, 279040)), (1, (0, 2359360)), (4, (0, 2359298)), (3, (0, 279040)), (2, (0, 262688)), (1, (0, 2359298)), (4, (0, 2359360)), (3, (0, 279040)), (2, (0, 278560)), (1, (0, 2097728)), (1, (0, 2113538)), (3, (0, 279040)), (3, (0, 279040)), (4, (0, 16482))]),
   ((0, 2376292), [(1, (0, 2113600)), (3, (0, 279040)), (3, (0, 279040)), (4, (0, 2113600)), (4, (0, 2359360)), (2, (0, 279040)), (3, (0, 279040)), (4, (0, 2113572)), (1, (0, 262212)), (2, (0, 16928)), (3, (0, 279040)), (1, (0, 2359360)), (1, (0, 16452)), (3, (0, 279040)), (2, (0, 262688)), (4, (0, 580)), (4, (0, 2359360)), (3, (0, 279040)), (2, (0, 278560)), (1, (0, 2097728)), (4, (0, 262212)), (3, (0, 279040)), (3, (0, 279040)), (1, (0, 2359812))]),
   ((0, 6438948), [(1, (0, 2113572)), (3, (0, 2113572)), (3, (0, 4341792)), (1, (0, 131108)), (1, (0, 4194340)), (3, (0, 6422532)), (3, (0, 2113572)), (4, (0, 6307840)), (1, (0, 147460)), (3, (0, 6422532)), (3, (0, 4341792)), (1, (0, 6291488)), (1, (0, 4210692)), (3, (0, 4341792)), (3, (0, 6422532)), (1, (0, 6307840)), (1, (0, 4341792)), (3, (0, 2113572)), (3, (0, 6422532)), (1, (0, 2228256)), (1, (0, 2244608)), (3, (0, 4341792)), (3, (0, 2113572)), (1, (0, 6422532))]),
   ((0, 6438982), [(1, (0, 2113600)), (2, (0, 4325440)), (3, (0, 4325440)), (4, (0, 6307840)), (4, (0, 2244608)), (3, (0, 4325440)), (2, (0, 4325378)), (4, (0, 6307840)), (1, (0, 147460)), (3, (0, 4325440)), (3, (0, 4325440)), (4, (0, 147460)), (1, (0, 4210692)), (3, (0, 4325440)), (3, (0, 4325440)), (1, (0, 6307840)), (4, (0, 2097222)), (2, (0, 131138)), (3, (0, 4325440)), (4, (0, 4210692)), (1, (0, 2244608)), (3, (0, 4325440)), (2, (0, 4194370)), (1, (0, 6422532))])]
private theorem fullChunk2_0_loses : ∀ s ∈ fullChunk2_0.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_1 : List (Position × Answers 5) :=
  [((0, 6439010), [(1, (0, 2113600)), (2, (0, 4325440)), (3, (0, 4325440)), (4, (0, 6307840)), (4, (0, 2244608)), (3, (0, 4325440)), (2, (0, 4325378)), (4, (0, 6307840)), (4, (0, 6291488)), (3, (0, 4325440)), (3, (0, 4325440)), (1, (0, 6291488)), (4, (0, 2228256)), (3, (0, 4325440)), (3, (0, 4325440)), (1, (0, 6307840)), (1, (0, 4341792)), (2, (0, 131138)), (3, (0, 4325440)), (1, (0, 2228256)), (1, (0, 2244608)), (3, (0, 4325440)), (2, (0, 4194370)), (4, (0, 16482))]),
   ((2, 36), [(1, (2, 32)), (3, (0, 38)), (3, (2, 32)), (1, (2, 32)), (1, (2, 32)), (3, (2, 4)), (3, (0, 38)), (4, (0, 38)), (4, (2, 32)), (3, (2, 4)), (3, (2, 32)), (4, (2, 4)), (4, (2, 32)), (3, (2, 32)), (3, (2, 4)), (4, (0, 38)), (4, (2, 4)), (3, (0, 38)), (3, (2, 4)), (4, (2, 4)), (4, (0, 38)), (3, (2, 32)), (3, (0, 38)), (4, (2, 32))]),
   ((2, 516), [(1, (2, 4)), (3, (0, 518)), (3, (2, 512)), (1, (2, 4)), (1, (2, 512)), (3, (2, 4)), (3, (0, 518)), (1, (2, 512)), (4, (2, 512)), (3, (2, 4)), (3, (2, 512)), (4, (2, 512)), (1, (0, 518)), (3, (2, 512)), (3, (2, 4)), (4, (0, 518)), (4, (2, 512)), (3, (0, 518)), (3, (2, 4)), (4, (2, 4)), (1, (2, 512)), (3, (2, 512)), (3, (0, 518)), (1, (0, 518))]),
   ((2, 1056), [(1, (2, 32)), (3, (0, 1058)), (3, (2, 32)), (1, (2, 1024)), (1, (2, 32)), (3, (2, 1024)), (3, (0, 1058)), (1, (2, 1024)), (4, (2, 1024)), (3, (2, 1024)), (3, (2, 32)), (4, (2, 1024)), (4, (2, 32)), (3, (2, 32)), (3, (2, 1024)), (1, (2, 1024)), (1, (0, 1058)), (3, (0, 1058)), (3, (2, 1024)), (1, (0, 1058)), (4, (0, 1058)), (3, (2, 32)), (3, (0, 1058)), (4, (2, 1024))]),
   ((2, 8224), [(1, (2, 32)), (3, (0, 8226)), (3, (2, 32)), (1, (2, 32)), (1, (2, 8192)), (3, (2, 8192)), (3, (0, 8226)), (1, (2, 8192)), (4, (2, 32)), (3, (2, 8192)), (3, (2, 32)), (1, (0, 8226)), (4, (2, 8192)), (3, (2, 32)), (3, (2, 8192)), (4, (0, 8226)), (1, (0, 8226)), (3, (0, 8226)), (3, (2, 8192)), (4, (2, 8192)), (1, (2, 8192)), (3, (2, 32)), (3, (0, 8226)), (4, (2, 8192))]),
   ((2, 16388), [(1, (2, 16384)), (3, (0, 16390)), (3, (2, 16384)), (1, (2, 4)), (1, (2, 4)), (3, (2, 4)), (3, (0, 16390)), (4, (0, 16390)), (1, (0, 16390)), (3, (2, 4)), (3, (2, 16384)), (4, (2, 16384)), (1, (0, 16390)), (3, (2, 16384)), (3, (2, 4)), (1, (2, 16384)), (4, (2, 4)), (3, (0, 16390)), (3, (2, 4)), (4, (2, 16384)), (1, (2, 16384)), (3, (2, 16384)), (3, (0, 16390)), (4, (2, 16384))]),
   ((2, 17408), [(1, (2, 16384)), (3, (0, 17410)), (3, (2, 16384)), (1, (2, 1024)), (4, (0, 17410)), (3, (2, 1024)), (3, (0, 17410)), (1, (2, 1024)), (4, (2, 1024)), (3, (2, 1024)), (3, (2, 16384)), (4, (2, 16384)), (1, (0, 17410)), (3, (2, 16384)), (3, (2, 1024)), (1, (2, 16384)), (1, (0, 17410)), (3, (0, 17410)), (3, (2, 1024)), (4, (2, 16384)), (1, (2, 16384)), (3, (2, 16384)), (3, (0, 17410)), (4, (2, 16384))]),
   ((2, 24576), [(1, (2, 16384)), (3, (0, 24578)), (3, (2, 16384)), (4, (0, 24578)), (1, (2, 8192)), (3, (2, 8192)), (3, (0, 24578)), (1, (2, 8192)), (1, (0, 24578)), (3, (2, 8192)), (3, (2, 16384)), (4, (2, 16384)), (4, (2, 8192)), (3, (2, 16384)), (3, (2, 8192)), (1, (2, 16384)), (1, (0, 24578)), (3, (0, 24578)), (3, (2, 8192)), (4, (2, 16384)), (1, (2, 16384)), (3, (2, 16384)), (3, (0, 24578)), (4, (2, 16384))])]
private theorem fullChunk2_1_loses : ∀ s ∈ fullChunk2_1.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_2 : List (Position × Answers 5) :=
  [((2, 131136), [(1, (2, 64)), (2, (0, 131138)), (3, (2, 131072)), (1, (2, 131072)), (4, (0, 131138)), (3, (2, 131072)), (2, (2, 131072)), (1, (2, 64)), (1, (0, 131138)), (3, (2, 131072)), (3, (2, 131072)), (4, (2, 131072)), (4, (2, 131072)), (3, (2, 131072)), (3, (2, 131072)), (4, (0, 131138)), (4, (2, 64)), (2, (2, 131072)), (3, (2, 131072)), (1, (0, 131138)), (1, (2, 131072)), (3, (2, 131072)), (2, (2, 64)), (4, (2, 64))]),
   ((2, 262148), [(1, (2, 4)), (3, (0, 262150)), (3, (2, 262144)), (1, (2, 262144)), (1, (2, 4)), (3, (2, 4)), (3, (0, 262150)), (1, (2, 262144)), (1, (0, 262150)), (3, (2, 4)), (3, (2, 262144)), (4, (2, 4)), (4, (2, 262144)), (3, (2, 262144)), (3, (2, 4)), (1, (2, 262144)), (4, (2, 262144)), (3, (0, 262150)), (3, (2, 4)), (4, (2, 262144)), (4, (0, 262150)), (3, (2, 262144)), (3, (0, 262150)), (1, (0, 262150))]),
   ((2, 2097184), [(1, (2, 2097152)), (3, (0, 2097186)), (3, (2, 32)), (1, (2, 32)), (1, (2, 32)), (3, (2, 2097152)), (3, (0, 2097186)), (4, (0, 2097186)), (4, (2, 2097152)), (3, (2, 2097152)), (3, (2, 32)), (1, (0, 2097186)), (4, (2, 2097152)), (3, (2, 32)), (3, (2, 2097152)), (1, (2, 2097152)), (4, (2, 2097152)), (3, (0, 2097186)), (3, (2, 2097152)), (1, (0, 2097186)), (1, (2, 2097152)), (3, (2, 32)), (3, (0, 2097186)), (4, (2, 32))]),
   ((2, 2097664), [(1, (2, 2097152)), (3, (0, 2097666)), (3, (2, 512)), (4, (0, 2097666)), (1, (2, 512)), (3, (2, 2097152)), (3, (0, 2097666)), (1, (2, 512)), (4, (2, 2097152)), (3, (2, 2097152)), (3, (2, 512)), (4, (2, 512)), (4, (2, 2097152)), (3, (2, 512)), (3, (2, 2097152)), (1, (2, 2097152)), (4, (2, 2097152)), (3, (0, 2097666)), (3, (2, 2097152)), (1, (0, 2097666)), (1, (2, 2097152)), (3, (2, 512)), (3, (0, 2097666)), (1, (0, 2097666))]),
   ((2, 2113536), [(1, (2, 2097152)), (3, (0, 2113538)), (3, (2, 16384)), (4, (0, 2113538)), (4, (0, 2113538)), (3, (2, 2097152)), (3, (0, 2113538)), (4, (0, 2113538)), (4, (2, 2097152)), (3, (2, 2097152)), (3, (2, 16384)), (4, (2, 16384)), (4, (2, 2097152)), (3, (2, 16384)), (3, (2, 2097152)), (1, (2, 2097152)), (4, (2, 2097152)), (3, (0, 2113538)), (3, (2, 2097152)), (4, (2, 16384)), (1, (2, 2097152)), (3, (2, 16384)), (3, (0, 2113538)), (4, (2, 16384))]),
   ((2, 2359296), [(1, (2, 2097152)), (3, (0, 2359298)), (3, (2, 262144)), (1, (2, 262144)), (4, (0, 2359298)), (3, (2, 2097152)), (3, (0, 2359298)), (1, (2, 262144)), (4, (2, 2097152)), (3, (2, 2097152)), (3, (2, 262144)), (1, (0, 2359298)), (4, (2, 2097152)), (3, (2, 262144)), (3, (2, 2097152)), (1, (2, 2097152)), (4, (2, 2097152)), (3, (0, 2359298)), (3, (2, 2097152)), (4, (2, 262144)), (1, (2, 2097152)), (3, (2, 262144)), (3, (0, 2359298)), (1, (0, 2359298))]),
   ((2, 4194368), [(1, (2, 64)), (2, (0, 4194370)), (3, (2, 4194304)), (4, (0, 4194370)), (1, (2, 4194304)), (3, (2, 4194304)), (2, (2, 4194304)), (1, (2, 64)), (4, (2, 4194304)), (3, (2, 4194304)), (3, (2, 4194304)), (1, (0, 4194370)), (1, (0, 4194370)), (3, (2, 4194304)), (3, (2, 4194304)), (1, (2, 4194304)), (4, (2, 64)), (2, (2, 64)), (3, (2, 4194304)), (4, (2, 4194304)), (4, (0, 4194370)), (3, (2, 4194304)), (2, (2, 4194304)), (4, (2, 64))]),
   ((4, 34), [(1, (4, 32)), (3, (4, 32)), (3, (0, 38)), (1, (4, 32)), (1, (4, 32)), (3, (4, 2)), (3, (4, 32)), (4, (4, 32)), (4, (0, 38)), (3, (4, 2)), (3, (0, 38)), (4, (4, 2)), (4, (0, 38)), (3, (0, 38)), (3, (4, 2)), (4, (4, 32)), (4, (4, 2)), (3, (4, 32)), (3, (4, 2)), (4, (4, 2)), (4, (4, 32)), (3, (0, 38)), (3, (4, 32)), (4, (0, 38))])]
private theorem fullChunk2_2_loses : ∀ s ∈ fullChunk2_2.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_3 : List (Position × Answers 5) :=
  [((4, 96), [(1, (4, 64)), (3, (4, 32)), (3, (0, 100)), (1, (4, 32)), (1, (4, 32)), (3, (4, 64)), (3, (4, 32)), (4, (4, 32)), (1, (4, 64)), (3, (4, 64)), (3, (0, 100)), (1, (0, 100)), (1, (4, 64)), (3, (0, 100)), (3, (4, 64)), (4, (4, 64)), (4, (4, 64)), (3, (4, 32)), (3, (4, 64)), (1, (0, 100)), (4, (4, 64)), (3, (0, 100)), (3, (4, 32)), (4, (0, 100))]),
   ((4, 514), [(1, (4, 2)), (3, (4, 512)), (3, (0, 518)), (1, (4, 2)), (1, (4, 512)), (3, (4, 2)), (3, (4, 512)), (1, (0, 518)), (4, (0, 518)), (3, (4, 2)), (3, (0, 518)), (4, (4, 512)), (1, (4, 512)), (3, (0, 518)), (3, (4, 2)), (4, (4, 512)), (4, (4, 512)), (3, (4, 512)), (3, (4, 2)), (4, (4, 2)), (1, (0, 518)), (3, (0, 518)), (3, (4, 512)), (1, (4, 512))]),
   ((4, 576), [(1, (4, 64)), (3, (4, 512)), (3, (0, 580)), (4, (0, 580)), (1, (4, 512)), (3, (4, 64)), (3, (4, 512)), (1, (0, 580)), (1, (4, 64)), (3, (4, 64)), (3, (0, 580)), (4, (4, 512)), (1, (4, 512)), (3, (0, 580)), (3, (4, 64)), (4, (4, 512)), (4, (4, 512)), (3, (4, 512)), (3, (4, 64)), (1, (0, 580)), (4, (4, 64)), (3, (0, 580)), (3, (4, 512)), (1, (4, 512))]),
   ((4, 16386), [(1, (4, 16384)), (3, (4, 16384)), (3, (0, 16390)), (1, (4, 2)), (1, (4, 2)), (3, (4, 2)), (3, (4, 16384)), (4, (4, 16384)), (1, (4, 16384)), (3, (4, 2)), (3, (0, 16390)), (4, (4, 16384)), (1, (4, 16384)), (3, (0, 16390)), (3, (4, 2)), (1, (0, 16390)), (4, (4, 2)), (3, (4, 16384)), (3, (4, 2)), (4, (4, 16384)), (1, (0, 16390)), (3, (0, 16390)), (3, (4, 16384)), (4, (0, 16390))]),
   ((4, 16448), [(1, (4, 16384)), (3, (4, 16384)), (3, (0, 16452)), (4, (0, 16452)), (4, (0, 16452)), (3, (4, 64)), (3, (4, 16384)), (4, (4, 16384)), (1, (4, 16384)), (3, (4, 64)), (3, (0, 16452)), (4, (4, 16384)), (1, (4, 16384)), (3, (0, 16452)), (3, (4, 64)), (4, (4, 64)), (4, (4, 64)), (3, (4, 16384)), (3, (4, 64)), (4, (4, 16384)), (4, (4, 64)), (3, (0, 16452)), (3, (4, 16384)), (4, (0, 16452))]),
   ((4, 131104), [(1, (4, 32)), (3, (4, 32)), (3, (0, 131108)), (1, (4, 131072)), (1, (4, 32)), (3, (4, 131072)), (3, (4, 32)), (4, (4, 131072)), (1, (4, 131072)), (3, (4, 131072)), (3, (0, 131108)), (4, (4, 131072)), (4, (0, 131108)), (3, (0, 131108)), (3, (4, 131072)), (4, (4, 131072)), (1, (0, 131108)), (3, (4, 32)), (3, (4, 131072)), (1, (0, 131108)), (4, (4, 32)), (3, (0, 131108)), (3, (4, 32)), (1, (4, 131072))]),
   ((4, 147456), [(1, (4, 16384)), (3, (4, 16384)), (3, (0, 147460)), (1, (4, 131072)), (4, (0, 147460)), (3, (4, 131072)), (3, (4, 16384)), (4, (4, 131072)), (1, (4, 131072)), (3, (4, 131072)), (3, (0, 147460)), (4, (4, 131072)), (1, (4, 16384)), (3, (0, 147460)), (3, (4, 131072)), (4, (4, 131072)), (1, (0, 147460)), (3, (4, 16384)), (3, (4, 131072)), (4, (4, 16384)), (1, (0, 147460)), (3, (0, 147460)), (3, (4, 16384)), (1, (4, 131072))]),
   ((4, 262146), [(1, (4, 2)), (3, (4, 262144)), (3, (0, 262150)), (1, (4, 262144)), (1, (4, 2)), (3, (4, 2)), (3, (4, 262144)), (1, (0, 262150)), (1, (4, 262144)), (3, (4, 2)), (3, (0, 262150)), (4, (4, 2)), (4, (0, 262150)), (3, (0, 262150)), (3, (4, 2)), (1, (0, 262150)), (4, (4, 262144)), (3, (4, 262144)), (3, (4, 2)), (4, (4, 262144)), (4, (4, 262144)), (3, (0, 262150)), (3, (4, 262144)), (1, (4, 262144))])]
private theorem fullChunk2_3_loses : ∀ s ∈ fullChunk2_3.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_4 : List (Position × Answers 5) :=
  [((4, 262208), [(1, (4, 64)), (3, (4, 262144)), (3, (0, 262212)), (1, (4, 262144)), (4, (0, 262212)), (3, (4, 64)), (3, (4, 262144)), (1, (0, 262212)), (1, (4, 262144)), (3, (4, 64)), (3, (0, 262212)), (1, (0, 262212)), (1, (4, 64)), (3, (0, 262212)), (3, (4, 64)), (4, (4, 64)), (4, (4, 262144)), (3, (4, 262144)), (3, (4, 64)), (4, (4, 262144)), (4, (4, 262144)), (3, (0, 262212)), (3, (4, 262144)), (1, (4, 262144))]),
   ((4, 2098176), [(1, (4, 2097152)), (3, (4, 2097152)), (2, (0, 2098180)), (1, (4, 1024)), (4, (0, 2098180)), (3, (4, 2097152)), (3, (4, 2097152)), (4, (4, 2097152)), (4, (0, 2098180)), (3, (4, 2097152)), (2, (4, 2097152)), (4, (4, 1024)), (1, (4, 1024)), (2, (4, 2097152)), (3, (4, 2097152)), (1, (0, 2098180)), (4, (4, 2097152)), (3, (4, 2097152)), (3, (4, 2097152)), (1, (0, 2098180)), (4, (4, 1024)), (2, (4, 1024)), (3, (4, 2097152)), (1, (4, 2097152))]),
   ((4, 2105344), [(1, (4, 2097152)), (3, (4, 2097152)), (2, (0, 2105348)), (4, (0, 2105348)), (1, (4, 8192)), (3, (4, 2097152)), (3, (4, 2097152)), (4, (4, 2097152)), (1, (4, 8192)), (3, (4, 2097152)), (2, (4, 2097152)), (1, (0, 2105348)), (4, (0, 2105348)), (2, (4, 2097152)), (3, (4, 2097152)), (4, (4, 8192)), (4, (4, 2097152)), (3, (4, 2097152)), (3, (4, 2097152)), (4, (4, 8192)), (1, (0, 2105348)), (2, (4, 8192)), (3, (4, 2097152)), (1, (4, 2097152))]),
   ((4, 4194336), [(1, (4, 32)), (3, (4, 32)), (3, (0, 4194340)), (1, (4, 32)), (1, (4, 4194304)), (3, (4, 4194304)), (3, (4, 32)), (4, (4, 4194304)), (4, (0, 4194340)), (3, (4, 4194304)), (3, (0, 4194340)), (1, (0, 4194340)), (1, (4, 4194304)), (3, (0, 4194340)), (3, (4, 4194304)), (4, (4, 32)), (1, (0, 4194340)), (3, (4, 32)), (3, (4, 4194304)), (4, (4, 4194304)), (4, (4, 4194304)), (3, (0, 4194340)), (3, (4, 32)), (1, (4, 4194304))]),
   ((4, 4210688), [(1, (4, 16384)), (3, (4, 16384)), (3, (0, 4210692)), (4, (0, 4210692)), (1, (4, 4194304)), (3, (4, 4194304)), (3, (4, 16384)), (4, (4, 4194304)), (1, (4, 16384)), (3, (4, 4194304)), (3, (0, 4210692)), (4, (4, 16384)), (1, (4, 4194304)), (3, (0, 4210692)), (3, (4, 4194304)), (1, (0, 4210692)), (1, (0, 4210692)), (3, (4, 16384)), (3, (4, 4194304)), (4, (4, 4194304)), (4, (4, 4194304)), (3, (0, 4210692)), (3, (4, 16384)), (1, (4, 4194304))]),
   ((6, 0), [(1, (6, 0)), (0, (2, 4)), (0, (4, 2)), (1, (6, 0)), (1, (6, 0)), (3, (6, 0)), (2, (2, 4)), (1, (2, 4)), (1, (4, 2)), (3, (6, 0)), (2, (4, 2)), (4, (6, 0)), (1, (4, 2)), (2, (4, 2)), (3, (6, 0)), (1, (2, 4)), (4, (6, 0)), (2, (2, 4)), (3, (6, 0)), (4, (6, 0)), (1, (2, 4)), (2, (4, 2)), (2, (2, 4)), (1, (4, 2))]),
   ((32, 6), [(1, (32, 4)), (3, (32, 4)), (3, (32, 2)), (1, (32, 4)), (1, (32, 4)), (3, (0, 38)), (3, (32, 4)), (4, (32, 4)), (4, (32, 2)), (3, (0, 38)), (3, (32, 2)), (4, (0, 38)), (4, (32, 2)), (3, (32, 2)), (3, (0, 38)), (4, (32, 4)), (4, (0, 38)), (3, (32, 4)), (3, (0, 38)), (4, (0, 38)), (4, (32, 4)), (3, (32, 2)), (3, (32, 4)), (4, (32, 2))]),
   ((32, 68), [(1, (32, 64)), (3, (32, 4)), (3, (32, 64)), (1, (32, 4)), (1, (32, 4)), (3, (0, 100)), (3, (32, 4)), (4, (32, 4)), (1, (0, 100)), (3, (0, 100)), (3, (32, 64)), (1, (32, 64)), (1, (0, 100)), (3, (32, 64)), (3, (0, 100)), (4, (32, 64)), (4, (0, 100)), (3, (32, 4)), (3, (0, 100)), (1, (32, 64)), (4, (32, 64)), (3, (32, 64)), (3, (32, 4)), (4, (32, 64))])]
private theorem fullChunk2_4_loses : ∀ s ∈ fullChunk2_4.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_5 : List (Position × Answers 5) :=
  [((32, 1026), [(1, (32, 2)), (3, (32, 1024)), (3, (32, 2)), (1, (32, 1024)), (1, (32, 2)), (3, (0, 1058)), (3, (32, 1024)), (1, (0, 1058)), (4, (32, 1024)), (3, (0, 1058)), (3, (32, 2)), (4, (0, 1058)), (4, (32, 2)), (3, (32, 2)), (3, (0, 1058)), (1, (0, 1058)), (1, (32, 1024)), (3, (32, 1024)), (3, (0, 1058)), (1, (32, 1024)), (4, (32, 1024)), (3, (32, 2)), (3, (32, 1024)), (4, (32, 1024))]),
   ((32, 1088), [(1, (32, 64)), (3, (32, 1024)), (3, (32, 64)), (1, (32, 1024)), (4, (0, 1120)), (3, (0, 1120)), (3, (32, 1024)), (1, (0, 1120)), (4, (32, 1024)), (3, (0, 1120)), (3, (32, 64)), (1, (32, 64)), (1, (0, 1120)), (3, (32, 64)), (3, (0, 1120)), (4, (32, 64)), (1, (32, 1024)), (3, (32, 1024)), (3, (0, 1120)), (1, (32, 1024)), (4, (32, 1024)), (3, (32, 64)), (3, (32, 1024)), (4, (32, 1024))]),
   ((32, 8194), [(1, (32, 2)), (3, (32, 8192)), (3, (32, 2)), (1, (32, 2)), (1, (32, 8192)), (3, (0, 8226)), (3, (32, 8192)), (1, (0, 8226)), (4, (32, 2)), (3, (0, 8226)), (3, (32, 2)), (1, (32, 8192)), (4, (32, 8192)), (3, (32, 2)), (3, (0, 8226)), (4, (32, 8192)), (1, (32, 8192)), (3, (32, 8192)), (3, (0, 8226)), (4, (0, 8226)), (1, (0, 8226)), (3, (32, 2)), (3, (32, 8192)), (4, (32, 8192))]),
   ((32, 8256), [(1, (32, 64)), (3, (32, 8192)), (3, (32, 64)), (4, (0, 8288)), (1, (32, 8192)), (3, (0, 8288)), (3, (32, 8192)), (1, (0, 8288)), (1, (0, 8288)), (3, (0, 8288)), (3, (32, 64)), (1, (32, 8192)), (4, (32, 8192)), (3, (32, 64)), (3, (0, 8288)), (4, (32, 8192)), (1, (32, 8192)), (3, (32, 8192)), (3, (0, 8288)), (1, (32, 64)), (4, (32, 64)), (3, (32, 64)), (3, (32, 8192)), (4, (32, 8192))]),
   ((32, 16896), [(1, (32, 16384)), (3, (32, 16384)), (3, (32, 16384)), (4, (0, 16928)), (1, (32, 512)), (2, (0, 16928)), (3, (32, 16384)), (4, (32, 16384)), (4, (32, 512)), (2, (32, 16384)), (3, (32, 16384)), (4, (0, 16928)), (1, (0, 16928)), (3, (32, 16384)), (2, (32, 512)), (4, (32, 512)), (1, (32, 16384)), (3, (32, 16384)), (2, (32, 16384)), (1, (32, 512)), (1, (0, 16928)), (3, (32, 16384)), (3, (32, 16384)), (4, (32, 16384))]),
   ((32, 131076), [(1, (32, 4)), (3, (32, 4)), (3, (32, 131072)), (1, (32, 131072)), (1, (32, 4)), (3, (0, 131108)), (3, (32, 4)), (4, (32, 131072)), (1, (0, 131108)), (3, (0, 131108)), (3, (32, 131072)), (4, (0, 131108)), (4, (32, 131072)), (3, (32, 131072)), (3, (0, 131108)), (4, (32, 131072)), (1, (32, 131072)), (3, (32, 4)), (3, (0, 131108)), (1, (32, 131072)), (4, (32, 4)), (3, (32, 131072)), (3, (32, 4)), (1, (0, 131108))]),
   ((32, 278528), [(1, (32, 16384)), (3, (32, 262144)), (3, (32, 262144)), (1, (32, 262144)), (4, (0, 278560)), (2, (0, 278560)), (3, (32, 262144)), (4, (32, 16384)), (1, (0, 278560)), (2, (32, 16384)), (3, (32, 262144)), (1, (32, 262144)), (4, (32, 262144)), (3, (32, 262144)), (2, (32, 262144)), (1, (0, 278560)), (1, (32, 16384)), (3, (32, 262144)), (2, (32, 262144)), (4, (0, 278560)), (4, (32, 262144)), (3, (32, 262144)), (3, (32, 262144)), (4, (32, 16384))]),
   ((32, 2097154), [(1, (32, 2097152)), (3, (32, 2097152)), (3, (32, 2)), (1, (32, 2)), (1, (32, 2)), (3, (0, 2097186)), (3, (32, 2097152)), (4, (32, 2097152)), (4, (32, 2097152)), (3, (0, 2097186)), (3, (32, 2)), (1, (32, 2097152)), (4, (32, 2097152)), (3, (32, 2)), (3, (0, 2097186)), (1, (0, 2097186)), (4, (0, 2097186)), (3, (32, 2097152)), (3, (0, 2097186)), (1, (32, 2097152)), (1, (0, 2097186)), (3, (32, 2)), (3, (32, 2097152)), (4, (32, 2))])]
private theorem fullChunk2_5_loses : ∀ s ∈ fullChunk2_5.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_6 : List (Position × Answers 5) :=
  [((32, 2097216), [(1, (32, 2097152)), (3, (32, 2097152)), (3, (32, 64)), (4, (0, 2097248)), (4, (0, 2097248)), (3, (0, 2097248)), (3, (32, 2097152)), (4, (32, 2097152)), (4, (32, 2097152)), (3, (0, 2097248)), (3, (32, 64)), (1, (32, 2097152)), (4, (32, 2097152)), (3, (32, 64)), (3, (0, 2097248)), (4, (32, 64)), (4, (0, 2097248)), (3, (32, 2097152)), (3, (0, 2097248)), (1, (32, 2097152)), (4, (32, 64)), (3, (32, 64)), (3, (32, 2097152)), (4, (32, 64))]),
   ((32, 2228224), [(1, (32, 2097152)), (3, (32, 2097152)), (3, (32, 131072)), (1, (32, 131072)), (4, (0, 2228256)), (3, (0, 2228256)), (3, (32, 2097152)), (4, (32, 2097152)), (4, (32, 2097152)), (3, (0, 2228256)), (3, (32, 131072)), (1, (32, 2097152)), (4, (32, 2097152)), (3, (32, 131072)), (3, (0, 2228256)), (4, (32, 131072)), (1, (32, 131072)), (3, (32, 2097152)), (3, (0, 2228256)), (1, (32, 2097152)), (1, (0, 2228256)), (3, (32, 131072)), (3, (32, 2097152)), (1, (0, 2228256))]),
   ((32, 4194308), [(1, (32, 4)), (3, (32, 4)), (3, (32, 4194304)), (1, (32, 4)), (1, (32, 4194304)), (3, (0, 4194340)), (3, (32, 4)), (4, (32, 4194304)), (4, (32, 4194304)), (3, (0, 4194340)), (3, (32, 4194304)), (1, (32, 4194304)), (1, (0, 4194340)), (3, (32, 4194304)), (3, (0, 4194340)), (4, (32, 4)), (1, (32, 4194304)), (3, (32, 4)), (3, (0, 4194340)), (4, (0, 4194340)), (4, (32, 4194304)), (3, (32, 4194304)), (3, (32, 4)), (1, (0, 4194340))]),
   ((32, 6291456), [(1, (32, 2097152)), (3, (32, 2097152)), (3, (32, 4194304)), (4, (0, 6291488)), (1, (32, 4194304)), (3, (0, 6291488)), (3, (32, 2097152)), (4, (32, 4194304)), (4, (32, 4194304)), (3, (0, 6291488)), (3, (32, 4194304)), (1, (32, 4194304)), (4, (32, 2097152)), (3, (32, 4194304)), (3, (0, 6291488)), (1, (0, 6291488)), (1, (32, 4194304)), (3, (32, 2097152)), (3, (0, 6291488)), (1, (32, 2097152)), (4, (32, 4194304)), (3, (32, 4194304)), (3, (32, 2097152)), (1, (0, 6291488))]),
   ((34, 0), [(1, (34, 0)), (0, (2, 32)), (3, (34, 0)), (1, (34, 0)), (1, (34, 0)), (0, (32, 2)), (2, (2, 32)), (1, (2, 32)), (4, (34, 0)), (2, (32, 2)), (3, (34, 0)), (1, (32, 2)), (4, (34, 0)), (3, (34, 0)), (2, (32, 2)), (1, (2, 32)), (1, (32, 2)), (2, (2, 32)), (2, (32, 2)), (1, (32, 2)), (1, (2, 32)), (3, (34, 0)), (2, (2, 32)), (4, (34, 0))]),
   ((36, 0), [(1, (36, 0)), (3, (36, 0)), (0, (4, 32)), (1, (36, 0)), (1, (36, 0)), (0, (32, 4)), (3, (36, 0)), (4, (36, 0)), (1, (4, 32)), (2, (32, 4)), (2, (4, 32)), (1, (32, 4)), (1, (4, 32)), (2, (4, 32)), (2, (32, 4)), (4, (36, 0)), (1, (32, 4)), (3, (36, 0)), (2, (32, 4)), (1, (32, 4)), (4, (36, 0)), (2, (4, 32)), (3, (36, 0)), (1, (4, 32))]),
   ((64, 516), [(1, (64, 4)), (3, (0, 580)), (3, (64, 512)), (4, (64, 512)), (1, (0, 580)), (3, (64, 4)), (3, (0, 580)), (1, (64, 512)), (1, (64, 4)), (3, (64, 4)), (3, (64, 512)), (4, (0, 580)), (1, (64, 512)), (3, (64, 512)), (3, (64, 4)), (4, (64, 512)), (4, (64, 512)), (3, (0, 580)), (3, (64, 4)), (1, (64, 512)), (4, (64, 4)), (3, (64, 512)), (3, (0, 580)), (1, (0, 580))]),
   ((64, 1056), [(1, (64, 32)), (3, (0, 1120)), (3, (64, 32)), (1, (0, 1120)), (4, (64, 1024)), (3, (64, 1024)), (3, (0, 1120)), (1, (64, 1024)), (4, (0, 1120)), (3, (64, 1024)), (3, (64, 32)), (1, (64, 32)), (1, (64, 1024)), (3, (64, 32)), (3, (64, 1024)), (4, (64, 32)), (1, (0, 1120)), (3, (0, 1120)), (3, (64, 1024)), (1, (64, 1024)), (4, (64, 1024)), (3, (64, 32)), (3, (0, 1120)), (4, (64, 1024))])]
private theorem fullChunk2_6_loses : ∀ s ∈ fullChunk2_6.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_7 : List (Position × Answers 5) :=
  [((64, 8224), [(1, (64, 32)), (3, (0, 8288)), (3, (64, 32)), (4, (64, 8192)), (1, (0, 8288)), (3, (64, 8192)), (3, (0, 8288)), (1, (64, 8192)), (1, (64, 8192)), (3, (64, 8192)), (3, (64, 32)), (1, (64, 8192)), (4, (0, 8288)), (3, (64, 32)), (3, (64, 8192)), (4, (64, 8192)), (1, (0, 8288)), (3, (0, 8288)), (3, (64, 8192)), (1, (64, 32)), (4, (64, 32)), (3, (64, 32)), (3, (0, 8288)), (4, (64, 8192))]),
   ((64, 16388), [(1, (64, 16384)), (3, (0, 16452)), (3, (64, 16384)), (4, (64, 16384)), (4, (64, 16384)), (3, (64, 4)), (3, (0, 16452)), (4, (0, 16452)), (1, (64, 16384)), (3, (64, 4)), (3, (64, 16384)), (4, (0, 16452)), (1, (64, 16384)), (3, (64, 16384)), (3, (64, 4)), (4, (64, 4)), (4, (64, 4)), (3, (0, 16452)), (3, (64, 4)), (4, (0, 16452)), (4, (64, 4)), (3, (64, 16384)), (3, (0, 16452)), (4, (64, 16384))]),
   ((64, 17408), [(1, (64, 16384)), (3, (0, 17472)), (3, (64, 16384)), (4, (64, 16384)), (4, (64, 16384)), (3, (64, 1024)), (3, (0, 17472)), (1, (64, 1024)), (1, (64, 16384)), (3, (64, 1024)), (3, (64, 16384)), (4, (0, 17472)), (1, (64, 16384)), (3, (64, 16384)), (3, (64, 1024)), (1, (0, 17472)), (1, (0, 17472)), (3, (0, 17472)), (3, (64, 1024)), (1, (64, 1024)), (4, (64, 1024)), (3, (64, 16384)), (3, (0, 17472)), (4, (64, 16384))]),
   ((64, 24576), [(1, (64, 16384)), (3, (0, 24640)), (3, (64, 16384)), (4, (64, 16384)), (4, (64, 16384)), (3, (64, 8192)), (3, (0, 24640)), (1, (64, 8192)), (1, (64, 16384)), (3, (64, 8192)), (3, (64, 16384)), (1, (64, 8192)), (1, (64, 16384)), (3, (64, 16384)), (3, (64, 8192)), (4, (64, 8192)), (1, (0, 24640)), (3, (0, 24640)), (3, (64, 8192)), (4, (0, 24640)), (1, (0, 24640)), (3, (64, 16384)), (3, (0, 24640)), (4, (64, 16384))]),
   ((64, 131074), [(1, (64, 2)), (2, (64, 131072)), (3, (64, 131072)), (1, (0, 131138)), (4, (64, 131072)), (3, (64, 131072)), (2, (0, 131138)), (1, (64, 2)), (1, (64, 131072)), (3, (64, 131072)), (3, (64, 131072)), (4, (0, 131138)), (4, (0, 131138)), (3, (64, 131072)), (3, (64, 131072)), (4, (64, 131072)), (4, (64, 2)), (2, (64, 131072)), (3, (64, 131072)), (1, (64, 131072)), (1, (0, 131138)), (3, (64, 131072)), (2, (64, 2)), (4, (64, 2))]),
   ((64, 262148), [(1, (64, 4)), (3, (0, 262212)), (3, (64, 262144)), (1, (0, 262212)), (4, (64, 262144)), (3, (64, 4)), (3, (0, 262212)), (1, (64, 262144)), (1, (64, 262144)), (3, (64, 4)), (3, (64, 262144)), (1, (64, 262144)), (1, (64, 4)), (3, (64, 262144)), (3, (64, 4)), (4, (64, 4)), (4, (64, 262144)), (3, (0, 262212)), (3, (64, 4)), (4, (0, 262212)), (4, (64, 262144)), (3, (64, 262144)), (3, (0, 262212)), (1, (0, 262212))]),
   ((64, 2097184), [(1, (64, 2097152)), (3, (0, 2097248)), (3, (64, 32)), (4, (64, 2097152)), (4, (64, 2097152)), (3, (64, 2097152)), (3, (0, 2097248)), (4, (0, 2097248)), (4, (0, 2097248)), (3, (64, 2097152)), (3, (64, 32)), (1, (64, 2097152)), (4, (0, 2097248)), (3, (64, 32)), (3, (64, 2097152)), (4, (64, 32)), (4, (64, 2097152)), (3, (0, 2097248)), (3, (64, 2097152)), (1, (64, 2097152)), (4, (64, 32)), (3, (64, 32)), (3, (0, 2097248)), (4, (64, 32))]),
   ((64, 2097664), [(1, (64, 2097152)), (3, (0, 2097728)), (3, (64, 512)), (4, (64, 2097152)), (4, (64, 2097152)), (3, (64, 2097152)), (3, (0, 2097728)), (1, (64, 512)), (4, (0, 2097728)), (3, (64, 2097152)), (3, (64, 512)), (1, (64, 2097152)), (1, (64, 512)), (3, (64, 512)), (3, (64, 2097152)), (4, (64, 512)), (4, (64, 2097152)), (3, (0, 2097728)), (3, (64, 2097152)), (1, (64, 2097152)), (1, (0, 2097728)), (3, (64, 512)), (3, (0, 2097728)), (1, (0, 2097728))])]
private theorem fullChunk2_7_loses : ∀ s ∈ fullChunk2_7.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_8 : List (Position × Answers 5) :=
  [((64, 2113536), [(1, (64, 2097152)), (3, (0, 2113600)), (3, (64, 16384)), (4, (64, 2097152)), (4, (64, 2097152)), (3, (64, 2097152)), (3, (0, 2113600)), (4, (0, 2113600)), (1, (64, 16384)), (3, (64, 2097152)), (3, (64, 16384)), (1, (64, 2097152)), (1, (64, 16384)), (3, (64, 16384)), (3, (64, 2097152)), (1, (0, 2113600)), (4, (64, 2097152)), (3, (0, 2113600)), (3, (64, 2097152)), (1, (64, 2097152)), (1, (0, 2113600)), (3, (64, 16384)), (3, (0, 2113600)), (4, (64, 16384))]),
   ((64, 2359296), [(1, (64, 2097152)), (3, (0, 2359360)), (3, (64, 262144)), (4, (64, 2097152)), (4, (64, 2097152)), (3, (64, 2097152)), (3, (0, 2359360)), (1, (64, 262144)), (1, (64, 262144)), (3, (64, 2097152)), (3, (64, 262144)), (1, (64, 2097152)), (4, (0, 2359360)), (3, (64, 262144)), (3, (64, 2097152)), (1, (0, 2359360)), (4, (64, 2097152)), (3, (0, 2359360)), (3, (64, 2097152)), (1, (64, 2097152)), (4, (64, 262144)), (3, (64, 262144)), (3, (0, 2359360)), (1, (0, 2359360))]),
   ((64, 4194306), [(1, (64, 2)), (2, (64, 4194304)), (3, (64, 4194304)), (4, (64, 4194304)), (1, (0, 4194370)), (3, (64, 4194304)), (2, (0, 4194370)), (1, (64, 2)), (4, (0, 4194370)), (3, (64, 4194304)), (3, (64, 4194304)), (1, (64, 4194304)), (1, (64, 4194304)), (3, (64, 4194304)), (3, (64, 4194304)), (1, (0, 4194370)), (4, (64, 2)), (2, (64, 2)), (3, (64, 4194304)), (4, (0, 4194370)), (4, (64, 4194304)), (3, (64, 4194304)), (2, (64, 4194304)), (4, (64, 2))]),
   ((66, 0), [(1, (66, 0)), (0, (2, 64)), (3, (66, 0)), (1, (2, 64)), (1, (2, 64)), (3, (66, 0)), (0, (64, 2)), (1, (66, 0)), (1, (64, 2)), (3, (66, 0)), (3, (66, 0)), (1, (64, 2)), (1, (64, 2)), (3, (66, 0)), (3, (66, 0)), (1, (2, 64)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (1, (64, 2)), (1, (2, 64)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))]),
   ((68, 0), [(1, (68, 0)), (2, (64, 4)), (0, (4, 64)), (1, (4, 64)), (1, (4, 64)), (3, (68, 0)), (0, (64, 4)), (1, (64, 4)), (1, (68, 0)), (3, (68, 0)), (2, (4, 64)), (1, (64, 4)), (1, (68, 0)), (2, (4, 64)), (3, (68, 0)), (4, (68, 0)), (4, (68, 0)), (2, (64, 4)), (3, (68, 0)), (1, (64, 4)), (4, (68, 0)), (2, (4, 64)), (2, (64, 4)), (1, (4, 64))]),
   ((96, 0), [(1, (96, 0)), (2, (64, 32)), (3, (96, 0)), (1, (32, 64)), (1, (32, 64)), (0, (32, 64)), (0, (64, 32)), (1, (64, 32)), (1, (64, 32)), (2, (32, 64)), (3, (96, 0)), (1, (96, 0)), (1, (64, 32)), (3, (96, 0)), (2, (32, 64)), (4, (96, 0)), (1, (32, 64)), (2, (64, 32)), (2, (32, 64)), (1, (96, 0)), (4, (96, 0)), (3, (96, 0)), (2, (64, 32)), (4, (96, 0))]),
   ((16384, 68), [(1, (16384, 64)), (3, (16384, 4)), (3, (16384, 64)), (4, (16384, 64)), (4, (16384, 64)), (3, (0, 16452)), (3, (16384, 4)), (4, (16384, 4)), (1, (16384, 64)), (3, (0, 16452)), (3, (16384, 64)), (4, (16384, 4)), (1, (16384, 64)), (3, (16384, 64)), (3, (0, 16452)), (4, (0, 16452)), (4, (0, 16452)), (3, (16384, 4)), (3, (0, 16452)), (4, (16384, 4)), (4, (0, 16452)), (3, (16384, 64)), (3, (16384, 4)), (4, (16384, 64))]),
   ((16384, 544), [(1, (16384, 32)), (3, (16384, 512)), (3, (16384, 512)), (4, (16384, 512)), (1, (0, 16928)), (2, (16384, 512)), (3, (16384, 512)), (4, (16384, 32)), (4, (0, 16928)), (2, (16384, 512)), (3, (16384, 512)), (4, (16384, 512)), (1, (16384, 512)), (3, (16384, 512)), (2, (0, 16928)), (4, (0, 16928)), (1, (16384, 32)), (3, (16384, 512)), (2, (16384, 32)), (1, (0, 16928)), (1, (16384, 512)), (3, (16384, 512)), (3, (16384, 512)), (4, (16384, 32))])]
private theorem fullChunk2_8_loses : ∀ s ∈ fullChunk2_8.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_9 : List (Position × Answers 5) :=
  [((16384, 1026), [(1, (16384, 2)), (3, (16384, 1024)), (3, (16384, 2)), (1, (0, 17410)), (4, (16384, 1024)), (3, (0, 17410)), (3, (16384, 1024)), (1, (0, 17410)), (4, (0, 17410)), (3, (0, 17410)), (3, (16384, 2)), (4, (16384, 1024)), (1, (16384, 1024)), (3, (16384, 2)), (3, (0, 17410)), (1, (16384, 1024)), (1, (16384, 1024)), (3, (16384, 1024)), (3, (0, 17410)), (4, (16384, 2)), (1, (16384, 2)), (3, (16384, 2)), (3, (16384, 1024)), (4, (16384, 1024))]),
   ((16384, 1088), [(1, (16384, 64)), (3, (16384, 1024)), (3, (16384, 64)), (4, (16384, 64)), (4, (16384, 1024)), (3, (0, 17472)), (3, (16384, 1024)), (1, (0, 17472)), (1, (16384, 64)), (3, (0, 17472)), (3, (16384, 64)), (4, (16384, 1024)), (1, (16384, 1024)), (3, (16384, 64)), (3, (0, 17472)), (1, (16384, 1024)), (1, (16384, 1024)), (3, (16384, 1024)), (3, (0, 17472)), (1, (0, 17472)), (4, (0, 17472)), (3, (16384, 64)), (3, (16384, 1024)), (4, (16384, 1024))]),
   ((16384, 8194), [(1, (16384, 2)), (3, (16384, 8192)), (3, (16384, 2)), (4, (16384, 8192)), (1, (0, 24578)), (3, (0, 24578)), (3, (16384, 8192)), (1, (0, 24578)), (1, (16384, 8192)), (3, (0, 24578)), (3, (16384, 2)), (4, (16384, 2)), (4, (0, 24578)), (3, (16384, 2)), (3, (0, 24578)), (1, (16384, 2)), (1, (16384, 8192)), (3, (16384, 8192)), (3, (0, 24578)), (4, (16384, 8192)), (1, (16384, 8192)), (3, (16384, 2)), (3, (16384, 8192)), (4, (16384, 8192))]),
   ((16384, 8256), [(1, (16384, 64)), (3, (16384, 8192)), (3, (16384, 64)), (4, (16384, 8192)), (4, (16384, 64)), (3, (0, 24640)), (3, (16384, 8192)), (1, (0, 24640)), (1, (16384, 8192)), (3, (0, 24640)), (3, (16384, 64)), (1, (0, 24640)), (1, (16384, 64)), (3, (16384, 64)), (3, (0, 24640)), (4, (0, 24640)), (1, (16384, 8192)), (3, (16384, 8192)), (3, (0, 24640)), (4, (16384, 8192)), (1, (16384, 8192)), (3, (16384, 64)), (3, (16384, 8192)), (4, (16384, 8192))]),
   ((16384, 131076), [(1, (16384, 4)), (3, (16384, 4)), (3, (16384, 131072)), (1, (0, 147460)), (4, (16384, 131072)), (3, (0, 147460)), (3, (16384, 4)), (4, (16384, 131072)), (1, (16384, 131072)), (3, (0, 147460)), (3, (16384, 131072)), (4, (16384, 131072)), (1, (16384, 4)), (3, (16384, 131072)), (3, (0, 147460)), (4, (0, 147460)), (1, (16384, 131072)), (3, (16384, 4)), (3, (0, 147460)), (4, (16384, 4)), (1, (16384, 131072)), (3, (16384, 131072)), (3, (16384, 4)), (1, (0, 147460))]),
   ((16384, 262176), [(1, (16384, 32)), (3, (16384, 262144)), (3, (16384, 262144)), (1, (0, 278560)), (4, (16384, 262144)), (2, (16384, 262144)), (3, (16384, 262144)), (4, (16384, 32)), (1, (16384, 262144)), (2, (16384, 32)), (3, (16384, 262144)), (1, (0, 278560)), (4, (0, 278560)), (3, (16384, 262144)), (2, (0, 278560)), (1, (16384, 262144)), (1, (16384, 32)), (3, (16384, 262144)), (2, (16384, 262144)), (4, (16384, 262144)), (4, (0, 278560)), (3, (16384, 262144)), (3, (16384, 262144)), (4, (16384, 32))]),
   ((16384, 2097154), [(1, (16384, 2097152)), (3, (16384, 2097152)), (3, (16384, 2)), (4, (16384, 2097152)), (4, (16384, 2097152)), (3, (0, 2113538)), (3, (16384, 2097152)), (4, (16384, 2097152)), (4, (0, 2113538)), (3, (0, 2113538)), (3, (16384, 2)), (4, (16384, 2)), (4, (0, 2113538)), (3, (16384, 2)), (3, (0, 2113538)), (1, (16384, 2097152)), (4, (0, 2113538)), (3, (16384, 2097152)), (3, (0, 2113538)), (4, (16384, 2)), (1, (16384, 2097152)), (3, (16384, 2)), (3, (16384, 2097152)), (4, (16384, 2))]),
   ((16384, 2097216), [(1, (16384, 2097152)), (3, (16384, 2097152)), (3, (16384, 64)), (4, (16384, 2097152)), (4, (16384, 2097152)), (3, (0, 2113600)), (3, (16384, 2097152)), (4, (16384, 2097152)), (1, (16384, 64)), (3, (0, 2113600)), (3, (16384, 64)), (1, (0, 2113600)), (1, (16384, 64)), (3, (16384, 64)), (3, (0, 2113600)), (1, (16384, 2097152)), (4, (0, 2113600)), (3, (16384, 2097152)), (3, (0, 2113600)), (1, (0, 2113600)), (1, (16384, 2097152)), (3, (16384, 64)), (3, (16384, 2097152)), (4, (16384, 64))])]
private theorem fullChunk2_9_loses : ∀ s ∈ fullChunk2_9.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_10 : List (Position × Answers 5) :=
  [((16384, 2228224), [(1, (16384, 2097152)), (3, (16384, 2097152)), (3, (16384, 131072)), (4, (16384, 2097152)), (4, (16384, 2097152)), (3, (0, 2244608)), (3, (16384, 2097152)), (4, (16384, 2097152)), (1, (16384, 131072)), (3, (0, 2244608)), (3, (16384, 131072)), (4, (16384, 131072)), (4, (0, 2244608)), (3, (16384, 131072)), (3, (0, 2244608)), (1, (16384, 2097152)), (1, (16384, 131072)), (3, (16384, 2097152)), (3, (0, 2244608)), (1, (0, 2244608)), (1, (16384, 2097152)), (3, (16384, 131072)), (3, (16384, 2097152)), (1, (0, 2244608))]),
   ((16384, 4194308), [(1, (16384, 4)), (3, (16384, 4)), (3, (16384, 4194304)), (4, (16384, 4194304)), (1, (0, 4210692)), (3, (0, 4210692)), (3, (16384, 4)), (4, (16384, 4194304)), (1, (16384, 4)), (3, (0, 4210692)), (3, (16384, 4194304)), (4, (16384, 4)), (1, (16384, 4194304)), (3, (16384, 4194304)), (3, (0, 4210692)), (1, (16384, 4194304)), (1, (16384, 4194304)), (3, (16384, 4)), (3, (0, 4210692)), (4, (16384, 4194304)), (4, (0, 4210692)), (3, (16384, 4194304)), (3, (16384, 4)), (1, (0, 4210692))]),
   ((16384, 6291456), [(1, (16384, 2097152)), (3, (16384, 2097152)), (3, (16384, 4194304)), (4, (16384, 4194304)), (4, (16384, 2097152)), (3, (0, 6307840)), (3, (16384, 2097152)), (4, (16384, 4194304)), (4, (0, 6307840)), (3, (0, 6307840)), (3, (16384, 4194304)), (1, (0, 6307840)), (1, (16384, 4194304)), (3, (16384, 4194304)), (3, (0, 6307840)), (1, (16384, 4194304)), (1, (16384, 4194304)), (3, (16384, 2097152)), (3, (0, 6307840)), (4, (16384, 4194304)), (1, (16384, 2097152)), (3, (16384, 4194304)), (3, (16384, 2097152)), (1, (0, 6307840))]),
   ((16386, 0), [(1, (16386, 0)), (0, (2, 16384)), (3, (16386, 0)), (1, (2, 16384)), (1, (2, 16384)), (2, (16384, 2)), (2, (2, 16384)), (1, (2, 16384)), (1, (16384, 2)), (2, (16384, 2)), (3, (16386, 0)), (4, (16386, 0)), (1, (16384, 2)), (3, (16386, 0)), (0, (16384, 2)), (1, (16386, 0)), (1, (16384, 2)), (2, (2, 16384)), (2, (16384, 2)), (4, (16386, 0)), (1, (16386, 0)), (3, (16386, 0)), (2, (2, 16384)), (4, (16386, 0))]),
   ((16388, 0), [(1, (16388, 0)), (3, (16388, 0)), (0, (4, 16384)), (1, (4, 16384)), (1, (4, 16384)), (2, (16384, 4)), (3, (16388, 0)), (4, (16388, 0)), (1, (16388, 0)), (2, (16384, 4)), (2, (4, 16384)), (4, (16388, 0)), (1, (16388, 0)), (2, (4, 16384)), (0, (16384, 4)), (1, (16384, 4)), (1, (16384, 4)), (3, (16388, 0)), (2, (16384, 4)), (4, (16388, 0)), (1, (16384, 4)), (2, (4, 16384)), (3, (16388, 0)), (1, (4, 16384))]),
   ((16416, 0), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (1, (32, 16384)), (1, (32, 16384)), (0, (32, 16384)), (3, (16416, 0)), (4, (16416, 0)), (1, (16384, 32)), (2, (16416, 0)), (3, (16416, 0)), (1, (32, 16384)), (1, (16384, 32)), (3, (16416, 0)), (0, (16384, 32)), (1, (16384, 32)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (1, (32, 16384)), (1, (16384, 32)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))]),
   ((16448, 0), [(1, (16448, 0)), (2, (64, 16384)), (3, (16448, 0)), (4, (16448, 0)), (4, (16448, 0)), (2, (16384, 64)), (0, (64, 16384)), (1, (64, 16384)), (1, (16448, 0)), (2, (16384, 64)), (3, (16448, 0)), (1, (64, 16384)), (1, (16448, 0)), (3, (16448, 0)), (0, (16384, 64)), (1, (16384, 64)), (1, (16384, 64)), (2, (64, 16384)), (2, (16384, 64)), (1, (64, 16384)), (1, (16384, 64)), (3, (16448, 0)), (2, (64, 16384)), (4, (16448, 0))]),
   ((2097152, 96), [(1, (2097152, 64)), (3, (2097152, 32)), (3, (0, 2097248)), (4, (2097152, 64)), (4, (2097152, 64)), (3, (2097152, 64)), (3, (2097152, 32)), (4, (2097152, 32)), (4, (2097152, 32)), (3, (2097152, 64)), (3, (0, 2097248)), (1, (2097152, 64)), (4, (2097152, 32)), (3, (0, 2097248)), (3, (2097152, 64)), (4, (0, 2097248)), (4, (2097152, 64)), (3, (2097152, 32)), (3, (2097152, 64)), (1, (2097152, 64)), (4, (0, 2097248)), (3, (0, 2097248)), (3, (2097152, 32)), (4, (0, 2097248))])]
private theorem fullChunk2_10_loses : ∀ s ∈ fullChunk2_10.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_11 : List (Position × Answers 5) :=
  [((2097152, 514), [(1, (2097152, 2)), (3, (2097152, 512)), (3, (0, 2097666)), (4, (2097152, 512)), (1, (0, 2097666)), (3, (2097152, 2)), (3, (2097152, 512)), (1, (0, 2097666)), (4, (2097152, 512)), (3, (2097152, 2)), (3, (0, 2097666)), (4, (0, 2097666)), (4, (2097152, 2)), (3, (0, 2097666)), (3, (2097152, 2)), (1, (2097152, 2)), (4, (2097152, 512)), (3, (2097152, 512)), (3, (2097152, 2)), (1, (2097152, 512)), (1, (2097152, 512)), (3, (0, 2097666)), (3, (2097152, 512)), (1, (2097152, 512))]),
   ((2097152, 576), [(1, (2097152, 64)), (3, (2097152, 512)), (3, (0, 2097728)), (4, (2097152, 512)), (4, (2097152, 64)), (3, (2097152, 64)), (3, (2097152, 512)), (1, (0, 2097728)), (4, (2097152, 512)), (3, (2097152, 64)), (3, (0, 2097728)), (1, (2097152, 64)), (1, (0, 2097728)), (3, (0, 2097728)), (3, (2097152, 64)), (4, (0, 2097728)), (4, (2097152, 512)), (3, (2097152, 512)), (3, (2097152, 64)), (1, (2097152, 512)), (1, (2097152, 512)), (3, (0, 2097728)), (3, (2097152, 512)), (1, (2097152, 512))]),
   ((2097152, 1028), [(1, (2097152, 4)), (3, (2097152, 1024)), (2, (2097152, 1024)), (1, (0, 2098180)), (4, (2097152, 1024)), (3, (2097152, 1024)), (3, (2097152, 1024)), (4, (2097152, 4)), (4, (2097152, 1024)), (3, (2097152, 1024)), (2, (2097152, 1024)), (4, (0, 2098180)), (1, (0, 2098180)), (2, (2097152, 4)), (3, (2097152, 1024)), (1, (2097152, 1024)), (4, (2097152, 4)), (3, (2097152, 1024)), (3, (2097152, 1024)), (1, (2097152, 1024)), (4, (0, 2098180)), (2, (0, 2098180)), (3, (2097152, 1024)), (1, (2097152, 4))]),
   ((2097152, 8196), [(1, (2097152, 4)), (3, (2097152, 8192)), (2, (2097152, 8192)), (4, (2097152, 8192)), (1, (0, 2105348)), (3, (2097152, 8192)), (3, (2097152, 8192)), (4, (2097152, 4)), (1, (0, 2105348)), (3, (2097152, 8192)), (2, (2097152, 4)), (1, (2097152, 8192)), (4, (2097152, 8192)), (2, (2097152, 8192)), (3, (2097152, 8192)), (4, (0, 2105348)), (4, (2097152, 4)), (3, (2097152, 8192)), (3, (2097152, 8192)), (4, (0, 2105348)), (1, (2097152, 8192)), (2, (0, 2105348)), (3, (2097152, 8192)), (1, (2097152, 4))]),
   ((2097152, 16386), [(1, (2097152, 16384)), (3, (2097152, 16384)), (3, (0, 2113538)), (4, (2097152, 16384)), (4, (2097152, 16384)), (3, (2097152, 2)), (3, (2097152, 16384)), (4, (2097152, 16384)), (4, (2097152, 2)), (3, (2097152, 2)), (3, (0, 2113538)), (4, (0, 2113538)), (4, (2097152, 2)), (3, (0, 2113538)), (3, (2097152, 2)), (1, (2097152, 16384)), (4, (2097152, 2)), (3, (2097152, 16384)), (3, (2097152, 2)), (4, (0, 2113538)), (1, (2097152, 16384)), (3, (0, 2113538)), (3, (2097152, 16384)), (4, (0, 2113538))]),
   ((2097152, 16448), [(1, (2097152, 16384)), (3, (2097152, 16384)), (3, (0, 2113600)), (4, (2097152, 16384)), (4, (2097152, 16384)), (3, (2097152, 64)), (3, (2097152, 16384)), (4, (2097152, 16384)), (1, (0, 2113600)), (3, (2097152, 64)), (3, (0, 2113600)), (1, (2097152, 64)), (1, (0, 2113600)), (3, (0, 2113600)), (3, (2097152, 64)), (1, (2097152, 16384)), (4, (2097152, 64)), (3, (2097152, 16384)), (3, (2097152, 64)), (1, (2097152, 64)), (1, (2097152, 16384)), (3, (0, 2113600)), (3, (2097152, 16384)), (4, (0, 2113600))]),
   ((2097152, 131104), [(1, (2097152, 32)), (3, (2097152, 32)), (3, (0, 2228256)), (1, (0, 2228256)), (4, (2097152, 131072)), (3, (2097152, 131072)), (3, (2097152, 32)), (4, (2097152, 131072)), (4, (2097152, 32)), (3, (2097152, 131072)), (3, (0, 2228256)), (1, (2097152, 32)), (4, (2097152, 131072)), (3, (0, 2228256)), (3, (2097152, 131072)), (4, (0, 2228256)), (1, (0, 2228256)), (3, (2097152, 32)), (3, (2097152, 131072)), (1, (2097152, 131072)), (1, (2097152, 131072)), (3, (0, 2228256)), (3, (2097152, 32)), (1, (2097152, 131072))]),
   ((2097152, 147456), [(1, (2097152, 16384)), (3, (2097152, 16384)), (3, (0, 2244608)), (4, (2097152, 16384)), (4, (2097152, 131072)), (3, (2097152, 131072)), (3, (2097152, 16384)), (4, (2097152, 131072)), (1, (0, 2244608)), (3, (2097152, 131072)), (3, (0, 2244608)), (4, (0, 2244608)), (4, (2097152, 131072)), (3, (0, 2244608)), (3, (2097152, 131072)), (1, (2097152, 16384)), (1, (0, 2244608)), (3, (2097152, 16384)), (3, (2097152, 131072)), (1, (2097152, 131072)), (1, (2097152, 131072)), (3, (0, 2244608)), (3, (2097152, 16384)), (1, (2097152, 131072))])]
private theorem fullChunk2_11_loses : ∀ s ∈ fullChunk2_11.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_12 : List (Position × Answers 5) :=
  [((2097152, 262146), [(1, (2097152, 2)), (3, (2097152, 262144)), (3, (0, 2359298)), (1, (0, 2359298)), (4, (2097152, 262144)), (3, (2097152, 2)), (3, (2097152, 262144)), (1, (0, 2359298)), (4, (2097152, 2)), (3, (2097152, 2)), (3, (0, 2359298)), (1, (2097152, 262144)), (4, (2097152, 262144)), (3, (0, 2359298)), (3, (2097152, 2)), (1, (2097152, 262144)), (4, (2097152, 262144)), (3, (2097152, 262144)), (3, (2097152, 2)), (4, (0, 2359298)), (1, (2097152, 2)), (3, (0, 2359298)), (3, (2097152, 262144)), (1, (2097152, 262144))]),
   ((2097152, 262208), [(1, (2097152, 64)), (3, (2097152, 262144)), (3, (0, 2359360)), (4, (2097152, 64)), (4, (2097152, 262144)), (3, (2097152, 64)), (3, (2097152, 262144)), (1, (0, 2359360)), (1, (0, 2359360)), (3, (2097152, 64)), (3, (0, 2359360)), (1, (2097152, 262144)), (4, (2097152, 262144)), (3, (0, 2359360)), (3, (2097152, 64)), (1, (2097152, 262144)), (4, (2097152, 262144)), (3, (2097152, 262144)), (3, (2097152, 64)), (1, (2097152, 64)), (4, (0, 2359360)), (3, (0, 2359360)), (3, (2097152, 262144)), (1, (2097152, 262144))]),
   ((2097152, 4194336), [(1, (2097152, 32)), (3, (2097152, 32)), (3, (0, 6291488)), (4, (2097152, 4194304)), (1, (0, 6291488)), (3, (2097152, 4194304)), (3, (2097152, 32)), (4, (2097152, 4194304)), (4, (2097152, 4194304)), (3, (2097152, 4194304)), (3, (0, 6291488)), (1, (2097152, 4194304)), (4, (2097152, 32)), (3, (0, 6291488)), (3, (2097152, 4194304)), (1, (2097152, 4194304)), (1, (0, 6291488)), (3, (2097152, 32)), (3, (2097152, 4194304)), (1, (2097152, 32)), (4, (0, 6291488)), (3, (0, 6291488)), (3, (2097152, 32)), (1, (2097152, 4194304))]),
   ((2097152, 4210688), [(1, (2097152, 16384)), (3, (2097152, 16384)), (3, (0, 6307840)), (4, (2097152, 4194304)), (4, (2097152, 16384)), (3, (2097152, 4194304)), (3, (2097152, 16384)), (4, (2097152, 4194304)), (4, (2097152, 4194304)), (3, (2097152, 4194304)), (3, (0, 6307840)), (1, (2097152, 4194304)), (1, (0, 6307840)), (3, (0, 6307840)), (3, (2097152, 4194304)), (1, (2097152, 4194304)), (1, (0, 6307840)), (3, (2097152, 16384)), (3, (2097152, 4194304)), (4, (0, 6307840)), (1, (2097152, 16384)), (3, (0, 6307840)), (3, (2097152, 16384)), (1, (2097152, 4194304))]),
   ((2097154, 0), [(1, (2097154, 0)), (0, (2, 2097152)), (2, (2097152, 2)), (1, (2, 2097152)), (1, (2, 2097152)), (3, (2097154, 0)), (2, (2, 2097152)), (1, (2, 2097152)), (4, (2097154, 0)), (3, (2097154, 0)), (2, (2097152, 2)), (1, (2097152, 2)), (4, (2097154, 0)), (2, (2097152, 2)), (3, (2097154, 0)), (1, (2097154, 0)), (4, (2097154, 0)), (2, (2, 2097152)), (3, (2097154, 0)), (1, (2097152, 2)), (1, (2097154, 0)), (0, (2097152, 2)), (2, (2, 2097152)), (1, (2097152, 2))]),
   ((2097156, 0), [(1, (2097156, 0)), (3, (2097156, 0)), (0, (4, 2097152)), (1, (4, 2097152)), (1, (4, 2097152)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (1, (4, 2097152)), (3, (2097156, 0)), (2, (2097156, 0)), (1, (2097152, 4)), (1, (4, 2097152)), (2, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 4)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 4)), (1, (2097152, 4)), (0, (2097152, 4)), (3, (2097156, 0)), (1, (2097156, 0))]),
   ((2097184, 0), [(1, (2097184, 0)), (3, (2097184, 0)), (2, (2097152, 32)), (1, (32, 2097152)), (1, (32, 2097152)), (0, (32, 2097152)), (3, (2097184, 0)), (4, (2097184, 0)), (4, (2097184, 0)), (2, (32, 2097152)), (2, (2097152, 32)), (1, (2097184, 0)), (4, (2097184, 0)), (2, (2097152, 32)), (2, (32, 2097152)), (1, (2097152, 32)), (1, (32, 2097152)), (3, (2097184, 0)), (2, (32, 2097152)), (1, (2097184, 0)), (1, (2097152, 32)), (0, (2097152, 32)), (3, (2097184, 0)), (1, (2097152, 32))]),
   ((2097216, 0), [(1, (2097216, 0)), (2, (64, 2097152)), (2, (2097152, 64)), (4, (2097216, 0)), (4, (2097216, 0)), (3, (2097216, 0)), (0, (64, 2097152)), (1, (64, 2097152)), (1, (64, 2097152)), (3, (2097216, 0)), (2, (2097152, 64)), (1, (2097216, 0)), (1, (64, 2097152)), (2, (2097152, 64)), (3, (2097216, 0)), (1, (2097152, 64)), (4, (2097216, 0)), (2, (64, 2097152)), (3, (2097216, 0)), (1, (2097216, 0)), (1, (2097152, 64)), (0, (2097152, 64)), (2, (64, 2097152)), (1, (2097152, 64))])]
private theorem fullChunk2_12_loses : ∀ s ∈ fullChunk2_12.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullChunk2_13 : List (Position × Answers 5) :=
  [((2113536, 0), [(1, (2113536, 0)), (3, (2113536, 0)), (2, (2097152, 16384)), (4, (2113536, 0)), (4, (2113536, 0)), (2, (16384, 2097152)), (3, (2113536, 0)), (4, (2113536, 0)), (1, (16384, 2097152)), (2, (16384, 2097152)), (2, (2097152, 16384)), (1, (2097152, 16384)), (1, (16384, 2097152)), (2, (2097152, 16384)), (0, (16384, 2097152)), (1, (2113536, 0)), (1, (16384, 2097152)), (3, (2113536, 0)), (2, (16384, 2097152)), (1, (2097152, 16384)), (1, (2113536, 0)), (0, (2097152, 16384)), (3, (2113536, 0)), (1, (2097152, 16384))])]
private theorem fullChunk2_13_loses : ∀ s ∈ fullChunk2_13.map Prod.fst, ¬ wins fullFast 2 s := by
  exact checkLoseLayer_sound (known := checkLoseLast fullFast) (depth := 1)
    (fun _ check => checkLoseLast_sound check) (by decide +kernel)

private def fullStates2 : List Position :=
  fullChunk2_0.map Prod.fst ++ fullChunk2_1.map Prod.fst ++ fullChunk2_2.map Prod.fst ++ fullChunk2_3.map Prod.fst ++ fullChunk2_4.map Prod.fst ++ fullChunk2_5.map Prod.fst ++ fullChunk2_6.map Prod.fst ++ fullChunk2_7.map Prod.fst ++ fullChunk2_8.map Prod.fst ++ fullChunk2_9.map Prod.fst ++ fullChunk2_10.map Prod.fst ++ fullChunk2_11.map Prod.fst ++ fullChunk2_12.map Prod.fst ++ fullChunk2_13.map Prod.fst
private theorem fullStates2_loses : ∀ s ∈ fullStates2, ¬ wins fullFast 2 s := by
  intro s member
  simp only [fullStates2, List.mem_append] at member
  rcases member with (((((((((((((member | member) | member) | member) | member) | member) | member) | member) | member) | member) | member) | member) | member) | member)
  · exact fullChunk2_0_loses s member
  · exact fullChunk2_1_loses s member
  · exact fullChunk2_2_loses s member
  · exact fullChunk2_3_loses s member
  · exact fullChunk2_4_loses s member
  · exact fullChunk2_5_loses s member
  · exact fullChunk2_6_loses s member
  · exact fullChunk2_7_loses s member
  · exact fullChunk2_8_loses s member
  · exact fullChunk2_9_loses s member
  · exact fullChunk2_10_loses s member
  · exact fullChunk2_11_loses s member
  · exact fullChunk2_12_loses s member
  · exact fullChunk2_13_loses s member

private def fullChunk3_0 : List (Position × Answers 5) :=
  [((6, 32), [(1, (6, 0)), (3, (4, 34)), (3, (2, 36)), (1, (6, 0)), (1, (6, 0)), (3, (6, 0)), (3, (4, 34)), (4, (4, 34)), (4, (2, 36)), (3, (6, 0)), (3, (2, 36)), (4, (6, 0)), (4, (2, 36)), (3, (2, 36)), (3, (6, 0)), (4, (4, 34)), (4, (6, 0)), (3, (4, 34)), (3, (6, 0)), (4, (6, 0)), (4, (4, 34)), (3, (2, 36)), (3, (4, 34)), (4, (2, 36))]),
   ((6, 512), [(1, (6, 0)), (3, (4, 514)), (3, (2, 516)), (1, (6, 0)), (1, (6, 0)), (3, (6, 0)), (3, (4, 514)), (1, (2, 516)), (4, (2, 516)), (3, (6, 0)), (3, (2, 516)), (4, (6, 0)), (1, (4, 514)), (3, (2, 516)), (3, (6, 0)), (4, (4, 514)), (4, (6, 0)), (3, (4, 514)), (3, (6, 0)), (4, (6, 0)), (1, (2, 516)), (3, (2, 516)), (3, (4, 514)), (1, (4, 514))]),
   ((6, 16384), [(1, (6, 0)), (3, (4, 16386)), (3, (2, 16388)), (1, (6, 0)), (1, (6, 0)), (3, (6, 0)), (3, (4, 16386)), (4, (4, 16386)), (1, (4, 16386)), (3, (6, 0)), (3, (2, 16388)), (4, (6, 0)), (1, (4, 16386)), (3, (2, 16388)), (3, (6, 0)), (1, (2, 16388)), (4, (6, 0)), (3, (4, 16386)), (3, (6, 0)), (4, (6, 0)), (1, (2, 16388)), (3, (2, 16388)), (3, (4, 16386)), (4, (2, 16388))]),
   ((6, 262144), [(1, (6, 0)), (3, (4, 262146)), (3, (2, 262148)), (1, (6, 0)), (1, (6, 0)), (3, (6, 0)), (3, (4, 262146)), (1, (2, 262148)), (1, (4, 262146)), (3, (6, 0)), (3, (2, 262148)), (4, (6, 0)), (4, (2, 262148)), (3, (2, 262148)), (3, (6, 0)), (1, (2, 262148)), (4, (6, 0)), (3, (4, 262146)), (3, (6, 0)), (4, (6, 0)), (4, (4, 262146)), (3, (2, 262148)), (3, (4, 262146)), (1, (4, 262146))]),
   ((34, 4), [(1, (34, 0)), (3, (32, 6)), (3, (34, 0)), (1, (34, 0)), (1, (34, 0)), (3, (2, 36)), (3, (32, 6)), (4, (32, 6)), (4, (34, 0)), (3, (2, 36)), (3, (34, 0)), (4, (2, 36)), (4, (34, 0)), (3, (34, 0)), (3, (2, 36)), (4, (32, 6)), (4, (2, 36)), (3, (32, 6)), (3, (2, 36)), (4, (2, 36)), (4, (32, 6)), (3, (34, 0)), (3, (32, 6)), (4, (34, 0))]),
   ((34, 1024), [(1, (34, 0)), (3, (32, 1026)), (3, (34, 0)), (1, (34, 0)), (1, (34, 0)), (3, (2, 1056)), (3, (32, 1026)), (1, (2, 1056)), (4, (34, 0)), (3, (2, 1056)), (3, (34, 0)), (4, (2, 1056)), (4, (34, 0)), (3, (34, 0)), (3, (2, 1056)), (1, (2, 1056)), (1, (32, 1026)), (3, (32, 1026)), (3, (2, 1056)), (1, (32, 1026)), (4, (32, 1026)), (3, (34, 0)), (3, (32, 1026)), (4, (34, 0))]),
   ((34, 8192), [(1, (34, 0)), (3, (32, 8194)), (3, (34, 0)), (1, (34, 0)), (1, (34, 0)), (3, (2, 8224)), (3, (32, 8194)), (1, (2, 8224)), (4, (34, 0)), (3, (2, 8224)), (3, (34, 0)), (1, (32, 8194)), (4, (34, 0)), (3, (34, 0)), (3, (2, 8224)), (4, (32, 8194)), (1, (32, 8194)), (3, (32, 8194)), (3, (2, 8224)), (4, (2, 8224)), (1, (2, 8224)), (3, (34, 0)), (3, (32, 8194)), (4, (34, 0))]),
   ((34, 2097152), [(1, (34, 0)), (3, (32, 2097154)), (3, (34, 0)), (1, (34, 0)), (1, (34, 0)), (3, (2, 2097184)), (3, (32, 2097154)), (4, (32, 2097154)), (4, (34, 0)), (3, (2, 2097184)), (3, (34, 0)), (1, (32, 2097154)), (4, (34, 0)), (3, (34, 0)), (3, (2, 2097184)), (1, (2, 2097184)), (4, (2, 2097184)), (3, (32, 2097154)), (3, (2, 2097184)), (1, (32, 2097154)), (1, (2, 2097184)), (3, (34, 0)), (3, (32, 2097154)), (4, (34, 0))])]
private theorem fullChunk3_0_loses : ∀ s ∈ fullChunk3_0.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_1 : List (Position × Answers 5) :=
  [((36, 2), [(1, (36, 0)), (3, (36, 0)), (3, (32, 6)), (1, (36, 0)), (1, (36, 0)), (3, (4, 34)), (3, (36, 0)), (4, (36, 0)), (4, (32, 6)), (3, (4, 34)), (3, (32, 6)), (4, (4, 34)), (4, (32, 6)), (3, (32, 6)), (3, (4, 34)), (4, (36, 0)), (4, (4, 34)), (3, (36, 0)), (3, (4, 34)), (4, (4, 34)), (4, (36, 0)), (3, (32, 6)), (3, (36, 0)), (4, (32, 6))]),
   ((36, 64), [(1, (36, 0)), (3, (36, 0)), (3, (32, 68)), (1, (36, 0)), (1, (36, 0)), (3, (4, 96)), (3, (36, 0)), (4, (36, 0)), (1, (4, 96)), (3, (4, 96)), (3, (32, 68)), (1, (32, 68)), (1, (4, 96)), (3, (32, 68)), (3, (4, 96)), (4, (36, 0)), (4, (4, 96)), (3, (36, 0)), (3, (4, 96)), (1, (32, 68)), (4, (36, 0)), (3, (32, 68)), (3, (36, 0)), (4, (32, 68))]),
   ((36, 131072), [(1, (36, 0)), (3, (36, 0)), (3, (32, 131076)), (1, (36, 0)), (1, (36, 0)), (3, (4, 131104)), (3, (36, 0)), (4, (36, 0)), (1, (4, 131104)), (3, (4, 131104)), (3, (32, 131076)), (4, (4, 131104)), (4, (32, 131076)), (3, (32, 131076)), (3, (4, 131104)), (4, (36, 0)), (1, (32, 131076)), (3, (36, 0)), (3, (4, 131104)), (1, (32, 131076)), (4, (36, 0)), (3, (32, 131076)), (3, (36, 0)), (1, (4, 131104))]),
   ((36, 4194304), [(1, (36, 0)), (3, (36, 0)), (3, (32, 4194308)), (1, (36, 0)), (1, (36, 0)), (3, (4, 4194336)), (3, (36, 0)), (4, (36, 0)), (4, (32, 4194308)), (3, (4, 4194336)), (3, (32, 4194308)), (1, (32, 4194308)), (1, (4, 4194336)), (3, (32, 4194308)), (3, (4, 4194336)), (4, (36, 0)), (1, (32, 4194308)), (3, (36, 0)), (3, (4, 4194336)), (4, (4, 4194336)), (4, (36, 0)), (3, (32, 4194308)), (3, (36, 0)), (1, (4, 4194336))]),
   ((38, 0), [(1, (36, 0)), (0, (2, 36)), (0, (4, 34)), (1, (36, 0)), (1, (36, 0)), (0, (32, 6)), (2, (2, 36)), (1, (2, 36)), (1, (4, 34)), (2, (32, 6)), (2, (4, 34)), (1, (32, 6)), (1, (4, 34)), (2, (4, 34)), (2, (32, 6)), (1, (2, 36)), (1, (32, 6)), (2, (2, 36)), (2, (32, 6)), (1, (32, 6)), (1, (2, 36)), (2, (4, 34)), (2, (2, 36)), (1, (4, 34))]),
   ((66, 25632), [(1, (66, 0)), (3, (0, 25698)), (3, (66, 0)), (1, (2, 1056)), (1, (2, 8224)), (3, (66, 0)), (3, (0, 25698)), (1, (66, 0)), (1, (64, 24576)), (3, (66, 0)), (3, (66, 0)), (1, (64, 8224)), (1, (64, 17408)), (3, (66, 0)), (3, (66, 0)), (1, (2, 17408)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (1, (64, 1056)), (1, (2, 24576)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))]),
   ((66, 131072), [(1, (66, 0)), (2, (64, 131074)), (3, (66, 0)), (1, (2, 131136)), (4, (64, 131074)), (3, (66, 0)), (2, (2, 131136)), (1, (66, 0)), (1, (64, 131074)), (3, (66, 0)), (3, (66, 0)), (4, (2, 131136)), (4, (2, 131136)), (3, (66, 0)), (3, (66, 0)), (4, (64, 131074)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (1, (64, 131074)), (1, (2, 131136)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))]),
   ((66, 2122756), [(1, (66, 0)), (3, (0, 2122822)), (3, (66, 0)), (4, (64, 2113536)), (4, (64, 2113536)), (3, (66, 0)), (3, (0, 2122822)), (1, (66, 0)), (1, (64, 24576)), (3, (66, 0)), (3, (66, 0)), (4, (2, 17408)), (1, (64, 17408)), (3, (66, 0)), (3, (66, 0)), (1, (2, 2113536)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (4, (2, 24576)), (1, (2, 2113536)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))])]
private theorem fullChunk3_1_loses : ∀ s ∈ fullChunk3_1.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_2 : List (Position × Answers 5) :=
  [((66, 2359812), [(1, (66, 0)), (3, (0, 2359878)), (3, (66, 0)), (1, (2, 262148)), (1, (2, 516)), (3, (66, 0)), (3, (0, 2359878)), (1, (66, 0)), (1, (64, 262148)), (3, (66, 0)), (3, (66, 0)), (1, (64, 2359296)), (1, (64, 516)), (3, (66, 0)), (3, (66, 0)), (1, (2, 2359296)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (1, (64, 2097664)), (1, (2, 2097664)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))]),
   ((66, 2376224), [(1, (66, 0)), (3, (0, 2376290)), (3, (66, 0)), (4, (64, 2113536)), (4, (64, 2359296)), (3, (66, 0)), (3, (0, 2376290)), (1, (66, 0)), (4, (2, 2097664)), (3, (66, 0)), (3, (66, 0)), (1, (64, 2359296)), (4, (2, 2359296)), (3, (66, 0)), (3, (66, 0)), (1, (2, 2359296)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (1, (64, 2097664)), (1, (2, 2113536)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))]),
   ((66, 4194304), [(1, (66, 0)), (2, (64, 4194306)), (3, (66, 0)), (4, (64, 4194306)), (1, (2, 4194368)), (3, (66, 0)), (2, (2, 4194368)), (1, (66, 0)), (4, (2, 4194368)), (3, (66, 0)), (3, (66, 0)), (1, (64, 4194306)), (1, (64, 4194306)), (3, (66, 0)), (3, (66, 0)), (1, (2, 4194368)), (4, (66, 0)), (2, (66, 0)), (3, (66, 0)), (4, (2, 4194368)), (4, (64, 4194306)), (3, (66, 0)), (2, (66, 0)), (4, (66, 0))]),
   ((68, 512), [(1, (68, 0)), (3, (4, 576)), (3, (64, 516)), (4, (64, 516)), (1, (4, 576)), (3, (68, 0)), (3, (4, 576)), (1, (64, 516)), (1, (68, 0)), (3, (68, 0)), (3, (64, 516)), (4, (4, 576)), (1, (68, 0)), (3, (64, 516)), (3, (68, 0)), (4, (68, 0)), (4, (68, 0)), (3, (4, 576)), (3, (68, 0)), (1, (64, 516)), (4, (68, 0)), (3, (64, 516)), (3, (4, 576)), (1, (4, 576))]),
   ((68, 16384), [(1, (68, 0)), (3, (4, 16448)), (3, (64, 16388)), (4, (64, 16388)), (4, (64, 16388)), (3, (68, 0)), (3, (4, 16448)), (4, (4, 16448)), (1, (68, 0)), (3, (68, 0)), (3, (64, 16388)), (4, (4, 16448)), (1, (68, 0)), (3, (64, 16388)), (3, (68, 0)), (4, (68, 0)), (4, (68, 0)), (3, (4, 16448)), (3, (68, 0)), (4, (4, 16448)), (4, (68, 0)), (3, (64, 16388)), (3, (4, 16448)), (4, (64, 16388))]),
   ((68, 262144), [(1, (68, 0)), (3, (4, 262208)), (3, (64, 262148)), (1, (4, 262208)), (4, (64, 262148)), (3, (68, 0)), (3, (4, 262208)), (1, (64, 262148)), (1, (68, 0)), (3, (68, 0)), (3, (64, 262148)), (1, (64, 262148)), (1, (68, 0)), (3, (64, 262148)), (3, (68, 0)), (4, (68, 0)), (4, (68, 0)), (3, (4, 262208)), (3, (68, 0)), (4, (4, 262208)), (4, (68, 0)), (3, (64, 262148)), (3, (4, 262208)), (1, (4, 262208))]),
   ((96, 1024), [(1, (96, 0)), (3, (32, 1088)), (3, (96, 0)), (1, (32, 1088)), (4, (64, 1056)), (3, (64, 1056)), (3, (32, 1088)), (1, (64, 1056)), (4, (32, 1088)), (3, (64, 1056)), (3, (96, 0)), (1, (96, 0)), (1, (64, 1056)), (3, (96, 0)), (3, (64, 1056)), (4, (96, 0)), (1, (32, 1088)), (3, (32, 1088)), (3, (64, 1056)), (1, (96, 0)), (4, (96, 0)), (3, (96, 0)), (3, (32, 1088)), (4, (96, 0))]),
   ((96, 8192), [(1, (96, 0)), (3, (32, 8256)), (3, (96, 0)), (4, (64, 8224)), (1, (32, 8256)), (3, (64, 8224)), (3, (32, 8256)), (1, (64, 8224)), (1, (64, 8224)), (3, (64, 8224)), (3, (96, 0)), (1, (96, 0)), (4, (32, 8256)), (3, (96, 0)), (3, (64, 8224)), (4, (96, 0)), (1, (32, 8256)), (3, (32, 8256)), (3, (64, 8224)), (1, (96, 0)), (4, (96, 0)), (3, (96, 0)), (3, (32, 8256)), (4, (96, 0))])]
private theorem fullChunk3_2_loses : ∀ s ∈ fullChunk3_2.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_3 : List (Position × Answers 5) :=
  [((96, 2097152), [(1, (96, 0)), (3, (32, 2097216)), (3, (96, 0)), (4, (64, 2097184)), (4, (64, 2097184)), (3, (64, 2097184)), (3, (32, 2097216)), (4, (32, 2097216)), (4, (32, 2097216)), (3, (64, 2097184)), (3, (96, 0)), (1, (96, 0)), (4, (32, 2097216)), (3, (96, 0)), (3, (64, 2097184)), (4, (96, 0)), (4, (64, 2097184)), (3, (32, 2097216)), (3, (64, 2097184)), (1, (96, 0)), (4, (96, 0)), (3, (96, 0)), (3, (32, 2097216)), (4, (96, 0))]),
   ((16386, 1024), [(1, (16386, 0)), (3, (16384, 1026)), (3, (16386, 0)), (1, (2, 17408)), (4, (16384, 1026)), (3, (2, 17408)), (3, (16384, 1026)), (1, (2, 17408)), (4, (2, 17408)), (3, (2, 17408)), (3, (16386, 0)), (4, (16386, 0)), (1, (16384, 1026)), (3, (16386, 0)), (3, (2, 17408)), (1, (16386, 0)), (1, (16384, 1026)), (3, (16384, 1026)), (3, (2, 17408)), (4, (16386, 0)), (1, (16386, 0)), (3, (16386, 0)), (3, (16384, 1026)), (4, (16386, 0))]),
   ((16386, 8192), [(1, (16386, 0)), (3, (16384, 8194)), (3, (16386, 0)), (4, (16384, 8194)), (1, (2, 24576)), (3, (2, 24576)), (3, (16384, 8194)), (1, (2, 24576)), (1, (16384, 8194)), (3, (2, 24576)), (3, (16386, 0)), (4, (16386, 0)), (4, (2, 24576)), (3, (16386, 0)), (3, (2, 24576)), (1, (16386, 0)), (1, (16384, 8194)), (3, (16384, 8194)), (3, (2, 24576)), (4, (16386, 0)), (1, (16386, 0)), (3, (16386, 0)), (3, (16384, 8194)), (4, (16386, 0))]),
   ((16386, 2097152), [(1, (16386, 0)), (3, (16384, 2097154)), (3, (16386, 0)), (4, (16384, 2097154)), (4, (16384, 2097154)), (3, (2, 2113536)), (3, (16384, 2097154)), (4, (16384, 2097154)), (4, (2, 2113536)), (3, (2, 2113536)), (3, (16386, 0)), (4, (16386, 0)), (4, (2, 2113536)), (3, (16386, 0)), (3, (2, 2113536)), (1, (16386, 0)), (4, (2, 2113536)), (3, (16384, 2097154)), (3, (2, 2113536)), (4, (16386, 0)), (1, (16386, 0)), (3, (16386, 0)), (3, (16384, 2097154)), (4, (16386, 0))]),
   ((16388, 64), [(1, (16388, 0)), (3, (16388, 0)), (3, (16384, 68)), (4, (16384, 68)), (4, (16384, 68)), (3, (4, 16448)), (3, (16388, 0)), (4, (16388, 0)), (1, (16388, 0)), (3, (4, 16448)), (3, (16384, 68)), (4, (16388, 0)), (1, (16388, 0)), (3, (16384, 68)), (3, (4, 16448)), (4, (4, 16448)), (4, (4, 16448)), (3, (16388, 0)), (3, (4, 16448)), (4, (16388, 0)), (4, (4, 16448)), (3, (16384, 68)), (3, (16388, 0)), (4, (16384, 68))]),
   ((16388, 131072), [(1, (16388, 0)), (3, (16388, 0)), (3, (16384, 131076)), (1, (4, 147456)), (4, (16384, 131076)), (3, (4, 147456)), (3, (16388, 0)), (4, (16388, 0)), (1, (16388, 0)), (3, (4, 147456)), (3, (16384, 131076)), (4, (16388, 0)), (1, (16388, 0)), (3, (16384, 131076)), (3, (4, 147456)), (4, (4, 147456)), (1, (16384, 131076)), (3, (16388, 0)), (3, (4, 147456)), (4, (16388, 0)), (1, (16384, 131076)), (3, (16384, 131076)), (3, (16388, 0)), (1, (4, 147456))]),
   ((16388, 4194304), [(1, (16388, 0)), (3, (16388, 0)), (3, (16384, 4194308)), (4, (16384, 4194308)), (1, (4, 4210688)), (3, (4, 4210688)), (3, (16388, 0)), (4, (16388, 0)), (1, (16388, 0)), (3, (4, 4210688)), (3, (16384, 4194308)), (4, (16388, 0)), (1, (16388, 0)), (3, (16384, 4194308)), (3, (4, 4210688)), (1, (16384, 4194308)), (1, (16384, 4194308)), (3, (16388, 0)), (3, (4, 4210688)), (4, (16388, 0)), (4, (4, 4210688)), (3, (16384, 4194308)), (3, (16388, 0)), (1, (4, 4210688))]),
   ((16416, 512), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (4, (16384, 544)), (1, (32, 16896)), (2, (16384, 544)), (3, (16416, 0)), (4, (16416, 0)), (4, (32, 16896)), (2, (16416, 0)), (3, (16416, 0)), (4, (16384, 544)), (1, (16384, 544)), (3, (16416, 0)), (2, (32, 16896)), (4, (32, 16896)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (1, (32, 16896)), (1, (16384, 544)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))])]
private theorem fullChunk3_3_loses : ∀ s ∈ fullChunk3_3.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_4 : List (Position × Answers 5) :=
  [((16416, 9282), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (1, (32, 1026)), (1, (32, 8194)), (3, (0, 25698)), (3, (16416, 0)), (4, (16416, 0)), (1, (16384, 8256)), (2, (16416, 0)), (3, (16416, 0)), (1, (32, 8256)), (1, (16384, 1088)), (3, (16416, 0)), (3, (0, 25698)), (1, (16384, 1026)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (1, (32, 1088)), (1, (16384, 8194)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))]),
   ((16416, 262144), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (1, (32, 278528)), (4, (16384, 262176)), (2, (16384, 262176)), (3, (16416, 0)), (4, (16416, 0)), (1, (16384, 262176)), (2, (16416, 0)), (3, (16416, 0)), (1, (32, 278528)), (4, (32, 278528)), (3, (16416, 0)), (2, (32, 278528)), (1, (16384, 262176)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (4, (16384, 262176)), (4, (32, 278528)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))]),
   ((16416, 2106436), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (4, (16384, 2097216)), (4, (16384, 2097216)), (3, (0, 2122852)), (3, (16416, 0)), (4, (16416, 0)), (1, (16384, 8256)), (2, (16416, 0)), (3, (16416, 0)), (1, (32, 2097216)), (1, (16384, 1088)), (3, (16416, 0)), (3, (0, 2122852)), (4, (32, 8256)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (1, (32, 2097216)), (4, (32, 1088)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))]),
   ((16416, 6422532), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (1, (32, 131076)), (1, (32, 4194308)), (3, (0, 6438948)), (3, (16416, 0)), (4, (16416, 0)), (1, (16384, 131076)), (2, (16416, 0)), (3, (16416, 0)), (1, (32, 6291456)), (1, (16384, 4194308)), (3, (16416, 0)), (3, (0, 6438948)), (1, (16384, 6291456)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (1, (32, 2228224)), (1, (16384, 2228224)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))]),
   ((16416, 6422594), [(1, (16416, 0)), (3, (16416, 0)), (3, (16416, 0)), (4, (16384, 6291456)), (4, (16384, 2228224)), (3, (0, 6439010)), (3, (16416, 0)), (4, (16416, 0)), (4, (32, 6291456)), (2, (16416, 0)), (3, (16416, 0)), (1, (32, 6291456)), (4, (32, 2228224)), (3, (16416, 0)), (3, (0, 6439010)), (1, (16384, 6291456)), (1, (16416, 0)), (3, (16416, 0)), (2, (16416, 0)), (1, (32, 2228224)), (1, (16384, 2228224)), (3, (16416, 0)), (3, (16416, 0)), (4, (16416, 0))]),
   ((16448, 4), [(1, (16448, 0)), (3, (16384, 68)), (3, (16448, 0)), (4, (16448, 0)), (4, (16448, 0)), (3, (64, 16388)), (3, (16384, 68)), (4, (16384, 68)), (1, (16448, 0)), (3, (64, 16388)), (3, (16448, 0)), (4, (16384, 68)), (1, (16448, 0)), (3, (16448, 0)), (3, (64, 16388)), (4, (64, 16388)), (4, (64, 16388)), (3, (16384, 68)), (3, (64, 16388)), (4, (16384, 68)), (4, (64, 16388)), (3, (16448, 0)), (3, (16384, 68)), (4, (16448, 0))]),
   ((16448, 1024), [(1, (16448, 0)), (3, (16384, 1088)), (3, (16448, 0)), (4, (16448, 0)), (4, (16448, 0)), (3, (64, 17408)), (3, (16384, 1088)), (1, (64, 17408)), (1, (16448, 0)), (3, (64, 17408)), (3, (16448, 0)), (4, (16384, 1088)), (1, (16448, 0)), (3, (16448, 0)), (3, (64, 17408)), (1, (16384, 1088)), (1, (16384, 1088)), (3, (16384, 1088)), (3, (64, 17408)), (1, (64, 17408)), (4, (64, 17408)), (3, (16448, 0)), (3, (16384, 1088)), (4, (16448, 0))]),
   ((16448, 8192), [(1, (16448, 0)), (3, (16384, 8256)), (3, (16448, 0)), (4, (16448, 0)), (4, (16448, 0)), (3, (64, 24576)), (3, (16384, 8256)), (1, (64, 24576)), (1, (16448, 0)), (3, (64, 24576)), (3, (16448, 0)), (1, (64, 24576)), (1, (16448, 0)), (3, (16448, 0)), (3, (64, 24576)), (4, (64, 24576)), (1, (16384, 8256)), (3, (16384, 8256)), (3, (64, 24576)), (4, (16384, 8256)), (1, (16384, 8256)), (3, (16448, 0)), (3, (16384, 8256)), (4, (16448, 0))])]
private theorem fullChunk3_4_loses : ∀ s ∈ fullChunk3_4.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_5 : List (Position × Answers 5) :=
  [((16448, 2097152), [(1, (16448, 0)), (3, (16384, 2097216)), (3, (16448, 0)), (4, (16448, 0)), (4, (16448, 0)), (3, (64, 2113536)), (3, (16384, 2097216)), (4, (16384, 2097216)), (1, (16448, 0)), (3, (64, 2113536)), (3, (16448, 0)), (1, (64, 2113536)), (1, (16448, 0)), (3, (16448, 0)), (3, (64, 2113536)), (1, (16384, 2097216)), (4, (64, 2113536)), (3, (16384, 2097216)), (3, (64, 2113536)), (1, (64, 2113536)), (1, (16384, 2097216)), (3, (16448, 0)), (3, (16384, 2097216)), (4, (16448, 0))]),
   ((16452, 0), [(1, (16448, 0)), (2, (64, 16388)), (0, (4, 16448)), (1, (4, 16448)), (1, (4, 16448)), (2, (16384, 68)), (0, (64, 16388)), (1, (64, 16388)), (1, (16448, 0)), (2, (16384, 68)), (2, (4, 16448)), (1, (64, 16388)), (1, (16448, 0)), (2, (4, 16448)), (0, (16384, 68)), (1, (16384, 68)), (1, (16384, 68)), (2, (64, 16388)), (2, (16384, 68)), (1, (64, 16388)), (1, (16384, 68)), (2, (4, 16448)), (2, (64, 16388)), (1, (4, 16448))]),
   ((16482, 0), [(1, (16448, 0)), (3, (16416, 0)), (3, (16448, 0)), (1, (34, 0)), (1, (34, 0)), (3, (66, 0)), (3, (16416, 0)), (1, (66, 0)), (1, (16448, 0)), (2, (16416, 0)), (3, (16448, 0)), (1, (96, 0)), (1, (16448, 0)), (3, (16448, 0)), (3, (66, 0)), (1, (16386, 0)), (1, (16416, 0)), (2, (66, 0)), (2, (16416, 0)), (1, (96, 0)), (1, (16386, 0)), (3, (16448, 0)), (2, (66, 0)), (4, (16448, 0))]),
   ((2097154, 512), [(1, (2097154, 0)), (3, (2097152, 514)), (3, (2, 2097664)), (4, (2097152, 514)), (1, (2, 2097664)), (3, (2097154, 0)), (3, (2097152, 514)), (1, (2, 2097664)), (4, (2097154, 0)), (3, (2097154, 0)), (3, (2, 2097664)), (4, (2, 2097664)), (4, (2097154, 0)), (3, (2, 2097664)), (3, (2097154, 0)), (1, (2097154, 0)), (4, (2097154, 0)), (3, (2097152, 514)), (3, (2097154, 0)), (1, (2097152, 514)), (1, (2097154, 0)), (3, (2, 2097664)), (3, (2097152, 514)), (1, (2097152, 514))]),
   ((2097154, 16384), [(1, (2097154, 0)), (3, (2097152, 16386)), (3, (2, 2113536)), (4, (2097152, 16386)), (4, (2097152, 16386)), (3, (2097154, 0)), (3, (2097152, 16386)), (4, (2097152, 16386)), (4, (2097154, 0)), (3, (2097154, 0)), (3, (2, 2113536)), (4, (2, 2113536)), (4, (2097154, 0)), (3, (2, 2113536)), (3, (2097154, 0)), (1, (2097154, 0)), (4, (2097154, 0)), (3, (2097152, 16386)), (3, (2097154, 0)), (4, (2, 2113536)), (1, (2097154, 0)), (3, (2, 2113536)), (3, (2097152, 16386)), (4, (2, 2113536))]),
   ((2097154, 262144), [(1, (2097154, 0)), (3, (2097152, 262146)), (3, (2, 2359296)), (1, (2, 2359296)), (4, (2097152, 262146)), (3, (2097154, 0)), (3, (2097152, 262146)), (1, (2, 2359296)), (4, (2097154, 0)), (3, (2097154, 0)), (3, (2, 2359296)), (1, (2097152, 262146)), (4, (2097154, 0)), (3, (2, 2359296)), (3, (2097154, 0)), (1, (2097154, 0)), (4, (2097154, 0)), (3, (2097152, 262146)), (3, (2097154, 0)), (4, (2, 2359296)), (1, (2097154, 0)), (3, (2, 2359296)), (3, (2097152, 262146)), (1, (2097152, 262146))]),
   ((2097156, 1024), [(1, (2097156, 0)), (3, (2097156, 0)), (2, (2097152, 1028)), (1, (4, 2098176)), (4, (2097152, 1028)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (4, (2097152, 1028)), (3, (2097156, 0)), (2, (2097156, 0)), (4, (4, 2098176)), (1, (4, 2098176)), (2, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 1028)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 1028)), (4, (4, 2098176)), (2, (4, 2098176)), (3, (2097156, 0)), (1, (2097156, 0))]),
   ((2097156, 8192), [(1, (2097156, 0)), (3, (2097156, 0)), (2, (2097152, 8196)), (4, (2097152, 8196)), (1, (4, 2105344)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (1, (4, 2105344)), (3, (2097156, 0)), (2, (2097156, 0)), (1, (2097152, 8196)), (4, (2097152, 8196)), (2, (2097156, 0)), (3, (2097156, 0)), (4, (4, 2105344)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (4, 2105344)), (1, (2097152, 8196)), (2, (4, 2105344)), (3, (2097156, 0)), (1, (2097156, 0))])]
private theorem fullChunk3_5_loses : ∀ s ∈ fullChunk3_5.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_6 : List (Position × Answers 5) :=
  [((2097156, 262722), [(1, (2097156, 0)), (3, (2097156, 0)), (3, (0, 2359878)), (1, (4, 262146)), (1, (4, 514)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (1, (4, 262208)), (3, (2097156, 0)), (2, (2097156, 0)), (1, (2097152, 262208)), (1, (4, 576)), (2, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 262146)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 576)), (1, (2097152, 514)), (3, (0, 2359878)), (3, (2097156, 0)), (1, (2097156, 0))]),
   ((2097156, 279136), [(1, (2097156, 0)), (3, (2097156, 0)), (3, (0, 2376292)), (4, (2097152, 16448)), (4, (2097152, 262208)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (1, (4, 262208)), (3, (2097156, 0)), (2, (2097156, 0)), (1, (2097152, 262208)), (1, (4, 16448)), (2, (2097156, 0)), (3, (2097156, 0)), (4, (4, 576)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 576)), (4, (4, 262208)), (3, (0, 2376292)), (3, (2097156, 0)), (1, (2097156, 0))]),
   ((2097156, 4341792), [(1, (2097156, 0)), (3, (2097156, 0)), (3, (0, 6438948)), (1, (4, 131104)), (1, (4, 4194336)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (1, (4, 147456)), (3, (2097156, 0)), (2, (2097156, 0)), (1, (2097152, 4194336)), (1, (4, 4210688)), (2, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 4210688)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 131104)), (1, (2097152, 147456)), (3, (0, 6438948)), (3, (2097156, 0)), (1, (2097156, 0))]),
   ((2097156, 4341826), [(1, (2097156, 0)), (3, (2097156, 0)), (3, (0, 6438982)), (4, (2097152, 4210688)), (4, (2097152, 147456)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (2097156, 0)), (1, (4, 147456)), (3, (2097156, 0)), (2, (2097156, 0)), (4, (4, 147456)), (1, (4, 4210688)), (2, (2097156, 0)), (3, (2097156, 0)), (1, (2097152, 4210688)), (4, (2097156, 0)), (3, (2097156, 0)), (3, (2097156, 0)), (4, (4, 4210688)), (1, (2097152, 147456)), (3, (0, 6438982)), (3, (2097156, 0)), (1, (2097156, 0))]),
   ((2097184, 64), [(1, (2097184, 0)), (3, (2097184, 0)), (3, (32, 2097216)), (4, (2097152, 96)), (4, (2097152, 96)), (3, (2097152, 96)), (3, (2097184, 0)), (4, (2097184, 0)), (4, (2097184, 0)), (3, (2097152, 96)), (3, (32, 2097216)), (1, (2097184, 0)), (4, (2097184, 0)), (3, (32, 2097216)), (3, (2097152, 96)), (4, (32, 2097216)), (4, (2097152, 96)), (3, (2097184, 0)), (3, (2097152, 96)), (1, (2097184, 0)), (4, (32, 2097216)), (3, (32, 2097216)), (3, (2097184, 0)), (4, (32, 2097216))]),
   ((2097184, 131072), [(1, (2097184, 0)), (3, (2097184, 0)), (3, (32, 2228224)), (1, (32, 2228224)), (4, (2097152, 131104)), (3, (2097152, 131104)), (3, (2097184, 0)), (4, (2097184, 0)), (4, (2097184, 0)), (3, (2097152, 131104)), (3, (32, 2228224)), (1, (2097184, 0)), (4, (2097184, 0)), (3, (32, 2228224)), (3, (2097152, 131104)), (4, (32, 2228224)), (1, (32, 2228224)), (3, (2097184, 0)), (3, (2097152, 131104)), (1, (2097184, 0)), (1, (2097152, 131104)), (3, (32, 2228224)), (3, (2097184, 0)), (1, (2097152, 131104))]),
   ((2097184, 4194304), [(1, (2097184, 0)), (3, (2097184, 0)), (3, (32, 6291456)), (4, (2097152, 4194336)), (1, (32, 6291456)), (3, (2097152, 4194336)), (3, (2097184, 0)), (4, (2097184, 0)), (4, (2097184, 0)), (3, (2097152, 4194336)), (3, (32, 6291456)), (1, (2097184, 0)), (4, (2097184, 0)), (3, (32, 6291456)), (3, (2097152, 4194336)), (1, (2097152, 4194336)), (1, (32, 6291456)), (3, (2097184, 0)), (3, (2097152, 4194336)), (1, (2097184, 0)), (4, (32, 6291456)), (3, (32, 6291456)), (3, (2097184, 0)), (1, (2097152, 4194336))]),
   ((2097216, 32), [(1, (2097216, 0)), (3, (2097152, 96)), (3, (64, 2097184)), (4, (2097216, 0)), (4, (2097216, 0)), (3, (2097216, 0)), (3, (2097152, 96)), (4, (2097152, 96)), (4, (2097152, 96)), (3, (2097216, 0)), (3, (64, 2097184)), (1, (2097216, 0)), (4, (2097152, 96)), (3, (64, 2097184)), (3, (2097216, 0)), (4, (64, 2097184)), (4, (2097216, 0)), (3, (2097152, 96)), (3, (2097216, 0)), (1, (2097216, 0)), (4, (64, 2097184)), (3, (64, 2097184)), (3, (2097152, 96)), (4, (64, 2097184))])]
private theorem fullChunk3_6_loses : ∀ s ∈ fullChunk3_6.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_7 : List (Position × Answers 5) :=
  [((2097216, 512), [(1, (2097216, 0)), (3, (2097152, 576)), (3, (64, 2097664)), (4, (2097216, 0)), (4, (2097216, 0)), (3, (2097216, 0)), (3, (2097152, 576)), (1, (64, 2097664)), (4, (2097152, 576)), (3, (2097216, 0)), (3, (64, 2097664)), (1, (2097216, 0)), (1, (64, 2097664)), (3, (64, 2097664)), (3, (2097216, 0)), (4, (64, 2097664)), (4, (2097216, 0)), (3, (2097152, 576)), (3, (2097216, 0)), (1, (2097216, 0)), (1, (2097152, 576)), (3, (64, 2097664)), (3, (2097152, 576)), (1, (2097152, 576))]),
   ((2097216, 16384), [(1, (2097216, 0)), (3, (2097152, 16448)), (3, (64, 2113536)), (4, (2097216, 0)), (4, (2097216, 0)), (3, (2097216, 0)), (3, (2097152, 16448)), (4, (2097152, 16448)), (1, (64, 2113536)), (3, (2097216, 0)), (3, (64, 2113536)), (1, (2097216, 0)), (1, (64, 2113536)), (3, (64, 2113536)), (3, (2097216, 0)), (1, (2097152, 16448)), (4, (2097216, 0)), (3, (2097152, 16448)), (3, (2097216, 0)), (1, (2097216, 0)), (1, (2097152, 16448)), (3, (64, 2113536)), (3, (2097152, 16448)), (4, (64, 2113536))]),
   ((2097216, 262144), [(1, (2097216, 0)), (3, (2097152, 262208)), (3, (64, 2359296)), (4, (2097216, 0)), (4, (2097216, 0)), (3, (2097216, 0)), (3, (2097152, 262208)), (1, (64, 2359296)), (1, (64, 2359296)), (3, (2097216, 0)), (3, (64, 2359296)), (1, (2097216, 0)), (4, (2097152, 262208)), (3, (64, 2359296)), (3, (2097216, 0)), (1, (2097152, 262208)), (4, (2097216, 0)), (3, (2097152, 262208)), (3, (2097216, 0)), (1, (2097216, 0)), (4, (64, 2359296)), (3, (64, 2359296)), (3, (2097152, 262208)), (1, (2097152, 262208))]),
   ((2097222, 0), [(1, (2097216, 0)), (3, (2097156, 0)), (3, (66, 0)), (1, (6, 0)), (1, (6, 0)), (3, (2097216, 0)), (3, (2097156, 0)), (1, (66, 0)), (1, (68, 0)), (3, (2097216, 0)), (2, (2097156, 0)), (1, (2097216, 0)), (1, (68, 0)), (2, (2097156, 0)), (3, (2097216, 0)), (1, (2097154, 0)), (4, (2097216, 0)), (2, (66, 0)), (3, (2097216, 0)), (1, (2097216, 0)), (1, (2097154, 0)), (3, (66, 0)), (2, (66, 0)), (1, (2097156, 0))]),
   ((2097248, 0), [(1, (2097216, 0)), (2, (64, 2097184)), (2, (2097152, 96)), (1, (32, 2097216)), (1, (32, 2097216)), (0, (32, 2097216)), (0, (64, 2097184)), (1, (64, 2097184)), (1, (64, 2097184)), (2, (32, 2097216)), (2, (2097152, 96)), (1, (2097216, 0)), (1, (64, 2097184)), (2, (2097152, 96)), (2, (32, 2097216)), (1, (2097152, 96)), (1, (32, 2097216)), (2, (64, 2097184)), (2, (32, 2097216)), (1, (2097216, 0)), (1, (2097152, 96)), (0, (2097152, 96)), (2, (64, 2097184)), (1, (2097152, 96))]),
   ((2113536, 2), [(1, (2113536, 0)), (3, (2113536, 0)), (3, (16384, 2097154)), (4, (2113536, 0)), (4, (2113536, 0)), (3, (2097152, 16386)), (3, (2113536, 0)), (4, (2113536, 0)), (4, (2097152, 16386)), (3, (2097152, 16386)), (3, (16384, 2097154)), (4, (16384, 2097154)), (4, (2097152, 16386)), (3, (16384, 2097154)), (3, (2097152, 16386)), (1, (2113536, 0)), (4, (2097152, 16386)), (3, (2113536, 0)), (3, (2097152, 16386)), (4, (16384, 2097154)), (1, (2113536, 0)), (3, (16384, 2097154)), (3, (2113536, 0)), (4, (16384, 2097154))]),
   ((2113536, 64), [(1, (2113536, 0)), (3, (2113536, 0)), (3, (16384, 2097216)), (4, (2113536, 0)), (4, (2113536, 0)), (3, (2097152, 16448)), (3, (2113536, 0)), (4, (2113536, 0)), (1, (16384, 2097216)), (3, (2097152, 16448)), (3, (16384, 2097216)), (1, (2097152, 16448)), (1, (16384, 2097216)), (3, (16384, 2097216)), (3, (2097152, 16448)), (1, (2113536, 0)), (4, (2097152, 16448)), (3, (2113536, 0)), (3, (2097152, 16448)), (1, (2097152, 16448)), (1, (2113536, 0)), (3, (16384, 2097216)), (3, (2113536, 0)), (4, (16384, 2097216))]),
   ((2113536, 131072), [(1, (2113536, 0)), (3, (2113536, 0)), (3, (16384, 2228224)), (4, (2113536, 0)), (4, (2113536, 0)), (3, (2097152, 147456)), (3, (2113536, 0)), (4, (2113536, 0)), (1, (16384, 2228224)), (3, (2097152, 147456)), (3, (16384, 2228224)), (4, (16384, 2228224)), (4, (2097152, 147456)), (3, (16384, 2228224)), (3, (2097152, 147456)), (1, (2113536, 0)), (1, (16384, 2228224)), (3, (2113536, 0)), (3, (2097152, 147456)), (1, (2097152, 147456)), (1, (2113536, 0)), (3, (16384, 2228224)), (3, (2113536, 0)), (1, (2097152, 147456))])]
private theorem fullChunk3_7_loses : ∀ s ∈ fullChunk3_7.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk3_8 : List (Position × Answers 5) :=
  [((2113536, 4194304), [(1, (2113536, 0)), (3, (2113536, 0)), (3, (16384, 6291456)), (4, (2113536, 0)), (4, (2113536, 0)), (3, (2097152, 4210688)), (3, (2113536, 0)), (4, (2113536, 0)), (4, (2097152, 4210688)), (3, (2097152, 4210688)), (3, (16384, 6291456)), (1, (2097152, 4210688)), (1, (16384, 6291456)), (3, (16384, 6291456)), (3, (2097152, 4210688)), (1, (2113536, 0)), (1, (16384, 6291456)), (3, (2113536, 0)), (3, (2097152, 4210688)), (4, (16384, 6291456)), (1, (2113536, 0)), (3, (16384, 6291456)), (3, (2113536, 0)), (1, (2097152, 4210688))]),
   ((2113538, 0), [(1, (2113536, 0)), (0, (2, 2113536)), (2, (2097152, 16386)), (1, (2, 2113536)), (1, (2, 2113536)), (2, (16384, 2097154)), (2, (2, 2113536)), (1, (2, 2113536)), (1, (16384, 2097154)), (2, (16384, 2097154)), (2, (2097152, 16386)), (1, (2097152, 16386)), (1, (16384, 2097154)), (2, (2097152, 16386)), (0, (16384, 2097154)), (1, (2113536, 0)), (1, (16384, 2097154)), (2, (2, 2113536)), (2, (16384, 2097154)), (1, (2097152, 16386)), (1, (2113536, 0)), (0, (2097152, 16386)), (2, (2, 2113536)), (1, (2097152, 16386))]),
   ((2113572, 0), [(1, (2113536, 0)), (3, (2113536, 0)), (3, (16416, 0)), (1, (36, 0)), (1, (36, 0)), (3, (2097156, 0)), (3, (2113536, 0)), (4, (2113536, 0)), (1, (16388, 0)), (2, (16416, 0)), (2, (2097156, 0)), (1, (2097184, 0)), (1, (16388, 0)), (2, (2097156, 0)), (3, (2097156, 0)), (1, (2113536, 0)), (1, (16416, 0)), (3, (2113536, 0)), (2, (16416, 0)), (1, (2097184, 0)), (1, (2113536, 0)), (3, (16416, 0)), (3, (2113536, 0)), (1, (2097156, 0))]),
   ((2113600, 0), [(1, (2113536, 0)), (2, (64, 2113536)), (2, (2097152, 16448)), (4, (2113536, 0)), (4, (2113536, 0)), (2, (16384, 2097216)), (0, (64, 2113536)), (1, (64, 2113536)), (4, (2097152, 16448)), (2, (16384, 2097216)), (2, (2097152, 16448)), (4, (16384, 2097216)), (4, (2097152, 16448)), (2, (2097152, 16448)), (0, (16384, 2097216)), (4, (64, 2113536)), (1, (16384, 2097216)), (2, (64, 2113536)), (2, (16384, 2097216)), (4, (16384, 2097216)), (4, (64, 2113536)), (0, (2097152, 16448)), (2, (64, 2113536)), (1, (2097152, 16448))])]
private theorem fullChunk3_8_loses : ∀ s ∈ fullChunk3_8.map Prod.fst, ¬ wins fullFast 3 s := by
  exact checkLoseLayer_sound (known := fullStates2.contains)
    (fun s check => fullStates2_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullStates3 : List Position :=
  fullChunk3_0.map Prod.fst ++ fullChunk3_1.map Prod.fst ++ fullChunk3_2.map Prod.fst ++ fullChunk3_3.map Prod.fst ++ fullChunk3_4.map Prod.fst ++ fullChunk3_5.map Prod.fst ++ fullChunk3_6.map Prod.fst ++ fullChunk3_7.map Prod.fst ++ fullChunk3_8.map Prod.fst
private theorem fullStates3_loses : ∀ s ∈ fullStates3, ¬ wins fullFast 3 s := by
  intro s member
  simp only [fullStates3, List.mem_append] at member
  rcases member with ((((((((member | member) | member) | member) | member) | member) | member) | member) | member)
  · exact fullChunk3_0_loses s member
  · exact fullChunk3_1_loses s member
  · exact fullChunk3_2_loses s member
  · exact fullChunk3_3_loses s member
  · exact fullChunk3_4_loses s member
  · exact fullChunk3_5_loses s member
  · exact fullChunk3_6_loses s member
  · exact fullChunk3_7_loses s member
  · exact fullChunk3_8_loses s member

private def fullChunk4_0 : List (Position × Answers 5) :=
  [((38, 0), [(1, (38, 0)), (3, (36, 2)), (3, (34, 4)), (1, (38, 0)), (1, (38, 0)), (3, (6, 32)), (3, (36, 2)), (4, (36, 2)), (4, (34, 4)), (3, (6, 32)), (3, (34, 4)), (4, (6, 32)), (4, (34, 4)), (3, (34, 4)), (3, (6, 32)), (4, (36, 2)), (4, (6, 32)), (3, (36, 2)), (3, (6, 32)), (4, (6, 32)), (4, (36, 2)), (3, (34, 4)), (3, (36, 2)), (4, (34, 4))]),
   ((16452, 0), [(1, (16452, 0)), (3, (16388, 64)), (3, (16448, 4)), (4, (16448, 4)), (4, (16448, 4)), (3, (68, 16384)), (3, (16388, 64)), (4, (16388, 64)), (1, (16452, 0)), (3, (68, 16384)), (3, (16448, 4)), (4, (16388, 64)), (1, (16452, 0)), (3, (16448, 4)), (3, (68, 16384)), (4, (68, 16384)), (4, (68, 16384)), (3, (16388, 64)), (3, (68, 16384)), (4, (16388, 64)), (4, (68, 16384)), (3, (16448, 4)), (3, (16388, 64)), (4, (16448, 4))]),
   ((16482, 9216), [(1, (16482, 0)), (3, (16416, 9282)), (3, (16482, 0)), (1, (34, 1024)), (1, (34, 8192)), (3, (66, 25632)), (3, (16416, 9282)), (1, (66, 25632)), (1, (16448, 8192)), (3, (66, 25632)), (3, (16482, 0)), (1, (96, 8192)), (1, (16448, 1024)), (3, (16482, 0)), (3, (66, 25632)), (1, (16386, 1024)), (1, (16416, 9282)), (3, (16416, 9282)), (3, (66, 25632)), (1, (96, 1024)), (1, (16386, 8192)), (3, (16482, 0)), (3, (16416, 9282)), (4, (16482, 0))]),
   ((16482, 6685184), [(1, (16482, 0)), (3, (16416, 262144)), (3, (16482, 0)), (4, (16448, 2097152)), (4, (16448, 2097152)), (3, (66, 4194304)), (3, (16416, 262144)), (4, (16416, 6422594)), (4, (34, 2097152)), (2, (16416, 512)), (3, (16482, 0)), (1, (96, 2097152)), (4, (34, 2097152)), (3, (16482, 0)), (3, (66, 4194304)), (1, (16386, 2097152)), (4, (66, 2376224)), (2, (66, 131072)), (2, (16416, 262144)), (1, (96, 2097152)), (1, (16386, 2097152)), (3, (16482, 0)), (2, (66, 4194304)), (4, (16482, 0))]),
   ((2097222, 262656), [(1, (2097222, 0)), (3, (2097156, 262722)), (3, (66, 2359812)), (1, (6, 262144)), (1, (6, 512)), (3, (2097222, 0)), (3, (2097156, 262722)), (1, (66, 2359812)), (1, (68, 262144)), (3, (2097222, 0)), (3, (66, 2359812)), (1, (2097216, 262144)), (1, (68, 512)), (3, (66, 2359812)), (3, (2097222, 0)), (1, (2097154, 262144)), (4, (2097222, 0)), (3, (2097156, 262722)), (3, (2097222, 0)), (1, (2097216, 512)), (1, (2097154, 512)), (3, (66, 2359812)), (3, (2097156, 262722)), (1, (2097156, 262722))]),
   ((2097222, 4350976), [(1, (2097222, 0)), (3, (2097156, 8192)), (3, (66, 4194304)), (4, (2097216, 16384)), (4, (2097216, 16384)), (3, (2097222, 0)), (3, (2097156, 8192)), (4, (2097156, 4341826)), (1, (68, 16384)), (3, (2097222, 0)), (2, (2097156, 1024)), (4, (6, 16384)), (1, (68, 16384)), (2, (2097156, 8192)), (3, (2097222, 0)), (1, (2097154, 16384)), (4, (2097222, 0)), (2, (66, 131072)), (3, (2097222, 0)), (4, (6, 16384)), (1, (2097154, 16384)), (3, (66, 4194304)), (2, (66, 4194304)), (4, (66, 2122756))]),
   ((2097248, 0), [(1, (2097248, 0)), (3, (2097184, 64)), (3, (96, 2097152)), (4, (2097216, 32)), (4, (2097216, 32)), (3, (2097216, 32)), (3, (2097184, 64)), (4, (2097184, 64)), (4, (2097184, 64)), (3, (2097216, 32)), (3, (96, 2097152)), (1, (2097248, 0)), (4, (2097184, 64)), (3, (96, 2097152)), (3, (2097216, 32)), (4, (96, 2097152)), (4, (2097216, 32)), (3, (2097184, 64)), (3, (2097216, 32)), (1, (2097248, 0)), (4, (96, 2097152)), (3, (96, 2097152)), (3, (2097184, 64)), (4, (96, 2097152))]),
   ((2113538, 0), [(1, (2113538, 0)), (3, (2113536, 2)), (3, (16386, 2097152)), (4, (2113536, 2)), (4, (2113536, 2)), (3, (2097154, 16384)), (3, (2113536, 2)), (4, (2113536, 2)), (4, (2097154, 16384)), (3, (2097154, 16384)), (3, (16386, 2097152)), (4, (16386, 2097152)), (4, (2097154, 16384)), (3, (16386, 2097152)), (3, (2097154, 16384)), (1, (2113538, 0)), (4, (2097154, 16384)), (3, (2113536, 2)), (3, (2097154, 16384)), (4, (16386, 2097152)), (1, (2113538, 0)), (3, (16386, 2097152)), (3, (2113536, 2)), (4, (16386, 2097152))])]
private theorem fullChunk4_0_loses : ∀ s ∈ fullChunk4_0.map Prod.fst, ¬ wins fullFast 4 s := by
  exact checkLoseLayer_sound (known := fullStates3.contains)
    (fun s check => fullStates3_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullChunk4_1 : List (Position × Answers 5) :=
  [((2113572, 271936), [(1, (2113572, 0)), (3, (2113572, 0)), (3, (16416, 262144)), (4, (2113536, 64)), (4, (2113536, 64)), (3, (2097156, 8192)), (3, (2113572, 0)), (4, (2113572, 0)), (1, (16388, 64)), (2, (16416, 512)), (2, (2097156, 1024)), (1, (2097184, 64)), (1, (16388, 64)), (2, (2097156, 8192)), (3, (2097156, 8192)), (4, (36, 64)), (4, (2097156, 279136)), (3, (2113572, 0)), (2, (16416, 262144)), (1, (2097184, 64)), (4, (36, 64)), (3, (16416, 262144)), (3, (2113572, 0)), (4, (16416, 2106436))]),
   ((2113572, 4325376), [(1, (2113572, 0)), (3, (2113572, 0)), (3, (16416, 6422532)), (1, (36, 131072)), (1, (36, 4194304)), (3, (2097156, 4341792)), (3, (2113572, 0)), (4, (2113572, 0)), (1, (16388, 131072)), (3, (2097156, 4341792)), (3, (16416, 6422532)), (1, (2097184, 4194304)), (1, (16388, 4194304)), (3, (16416, 6422532)), (3, (2097156, 4341792)), (1, (2113536, 4194304)), (1, (16416, 6422532)), (3, (2113572, 0)), (3, (2097156, 4341792)), (1, (2097184, 131072)), (1, (2113536, 131072)), (3, (16416, 6422532)), (3, (2113572, 0)), (1, (2097156, 4341792))]),
   ((2113600, 0), [(1, (2113600, 0)), (3, (2113536, 64)), (3, (16448, 2097152)), (4, (2113600, 0)), (4, (2113600, 0)), (3, (2097216, 16384)), (3, (2113536, 64)), (4, (2113536, 64)), (1, (16448, 2097152)), (3, (2097216, 16384)), (3, (16448, 2097152)), (1, (2097216, 16384)), (1, (16448, 2097152)), (3, (16448, 2097152)), (3, (2097216, 16384)), (1, (2113536, 64)), (4, (2097216, 16384)), (3, (2113536, 64)), (3, (2097216, 16384)), (1, (2097216, 16384)), (1, (2113536, 64)), (3, (16448, 2097152)), (3, (2113536, 64)), (4, (16448, 2097152))])]
private theorem fullChunk4_1_loses : ∀ s ∈ fullChunk4_1.map Prod.fst, ¬ wins fullFast 4 s := by
  exact checkLoseLayer_sound (known := fullStates3.contains)
    (fun s check => fullStates3_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullStates4 : List Position :=
  fullChunk4_0.map Prod.fst ++ fullChunk4_1.map Prod.fst
private theorem fullStates4_loses : ∀ s ∈ fullStates4, ¬ wins fullFast 4 s := by
  intro s member
  simp only [fullStates4, List.mem_append] at member
  rcases member with (member | member)
  · exact fullChunk4_0_loses s member
  · exact fullChunk4_1_loses s member

private def fullChunk5_0 : List (Position × Answers 5) :=
  [((2113638, 14663577), [(1, (2113600, 0)), (3, (2113572, 271936)), (3, (16482, 6685184)), (1, (38, 0)), (1, (38, 0)), (3, (2097222, 4350976)), (3, (2113572, 271936)), (4, (2113572, 4325376)), (1, (16452, 0)), (3, (2097222, 4350976)), (3, (16482, 6685184)), (1, (2097248, 0)), (1, (16452, 0)), (3, (16482, 6685184)), (3, (2097222, 4350976)), (1, (2113538, 0)), (4, (2097222, 262656)), (3, (2113572, 271936)), (3, (2097222, 4350976)), (1, (2097248, 0)), (1, (2113538, 0)), (3, (16482, 6685184)), (3, (2113572, 271936)), (4, (16482, 9216))])]
private theorem fullChunk5_0_loses : ∀ s ∈ fullChunk5_0.map Prod.fst, ¬ wins fullFast 5 s := by
  exact checkLoseLayer_sound (known := fullStates4.contains)
    (fun s check => fullStates4_loses s (List.contains_iff_mem.mp check)) (by decide +kernel)

private def fullStates5 : List Position :=
  fullChunk5_0.map Prod.fst
private theorem fullStates5_loses : ∀ s ∈ fullStates5, ¬ wins fullFast 5 s := by
  intro s member
  simp only [fullStates5] at member
  exact fullChunk5_0_loses s member

private theorem full_identity_bad_branch : ¬ wins fullTable 5 (next emptyPosition (fullTable 0 1)) := by
  rw [← fullFast_eq]
  apply fullStates5_loses
  decide +kernel


private theorem full_no_six_queries : ¬ wins fullTable 6 emptyPosition := by
  rintro (done | ⟨first, strategy⟩)
  · have notAlready : isolated emptyPosition = false := by decide +kernel
    simp [notAlready] at done
  · exact full_identity_bad_branch (reduce_first_query first 5 1 (strategy 1))

private def coarsen : Fin 5 → Fin 4 := fun c =>
  ([(0 : Fin 4), 1, 1, 2, 3][c.val]?).getD 0
private theorem coarsen_symbols : ∀ c, traceSymbols (coarsen c) = trace (fullSymbols c) := by
  decide +kernel

private theorem matching_refinement (r i : Hidden) (c : Fin 5) :
    member (fullTable r c) i = true → member (traceTable r (coarsen c)) i = true := by
  simp only [fullTable, traceTable, makeTable_member, id_eq, decide_eq_true_eq, coarsen_symbols]
  exact congrArg trace

private def covered (fine coarse : Position) : Prop :=
  ∀ i, (member fine.1 i = true → member coarse.1 i = true) ∧
    (compatible fine i = true → compatible coarse i = true)

private theorem coverNext {fine coarse : Position} (kept : covered fine coarse)
    {fineMatch coarseMatch : Mask}
    (refines : ∀ i, member fineMatch i = true → member coarseMatch i = true) :
    covered (next fine fineMatch) (next coarse coarseMatch) := by
  intro i
  specialize kept i
  have refined := refines i
  simp only [compatible, next, member_or, member_and, member_complement,
    Bool.and_eq_true_iff, Bool.or_eq_true_iff] at kept ⊢
  rcases kept with ⟨clean, all⟩
  constructor
  · rintro ⟨first, fits⟩
    exact ⟨clean first, refined fits⟩
  · rcases (show (member coarseMatch i = false ∨ member coarseMatch i = true) by
      cases member coarseMatch i <;> simp) with erased | succeeded
    · rintro (⟨_,h⟩ | ⟨_,h⟩ | ⟨hf,_⟩)
      · simp [refined h] at erased
      · simp [refined h] at erased
      · exact Or.inr (Or.inr ⟨clean hf, by simp [erased]⟩)
    · rintro (⟨hf,_⟩ | ⟨hf,_⟩ | ⟨hf,_⟩)
      · exact Or.inl ⟨clean hf, succeeded⟩
      · rcases all (Or.inr hf) with h | h
        · exact Or.inl ⟨h, succeeded⟩
        · exact Or.inr (Or.inl ⟨h, succeeded⟩)
      · exact Or.inl ⟨clean hf, succeeded⟩

private theorem cover_isolated {fine coarse : Position} (known : covered fine coarse)
    (done : isolated coarse = true) : isolated fine = true := by
  simp only [isolated, decide_eq_true_eq] at done ⊢
  apply (Finset.card_le_card ?_).trans done
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (known i).2 hi

private theorem stronger_observations (d : Nat) {fine coarse : Position}
    (known : covered fine coarse) (readable : wins traceTable d coarse) : wins fullTable d fine := by
  induction d generalizing fine coarse with
  | zero => exact cover_isolated known readable
  | succ d ih =>
    rcases readable with done | ⟨r, plans⟩
    · exact Or.inl (cover_isolated known done)
    · exact Or.inr ⟨r, fun c => ih (coverNext known (fun i => matching_refinement r i c)) (plans (coarsen c))⟩

private theorem class_refinement (d : Nat) :
    wins traceTable d emptyPosition → wins fullTable d emptyPosition :=
  stronger_observations d (fun _ => ⟨id,id⟩)

/-- Seven readings are necessary and sufficient for either alphabet with
at most one unmarked substitution. The adversary may choose its symbol
after seeing the current reference. -/
theorem substitution_optimum :
    (¬ wins traceTable 6 emptyPosition ∧ wins traceTable 7 emptyPosition) ∧
    (¬ wins fullTable 6 emptyPosition ∧ wins fullTable 7 emptyPosition) :=
  ⟨⟨fun t => full_no_six_queries (class_refinement 6 t), trace_seven_queries⟩,
    ⟨full_no_six_queries, class_refinement 7 trace_seven_queries⟩⟩

end D5.S3.Geometry.UnitQuaternions.Holonomy.OctantSubstitutionReadout
