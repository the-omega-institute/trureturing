/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FourteenLocalScreen
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The fourteen-slot local cube forces a large chosen bank and bounds opposite occupancy. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9NearFifteenOppositeEdge
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositeStarBound

/-!
# The fourteen-slot local screen

Both parity banks use the same slot coordinates. The three active flips
change the slice, the two inactive flips preserve the slice and side,
and the transverse flip changes the side. Every flip changes parity.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenLocalScreen

open Q9NearFifteenOppositeEdge
open scoped BigOperators

/-- The active slice, transverse side and first inactive bit. -/
abbrev Slot := Fin 8 × Bool × Bool

/-- Read either parity bank at a slot. -/
def atSlot (occupied : Occupancy) (x : Slot) : Bool :=
  occupied x.1 x.2.1 x.2.2

/-- The five free flips, in inactive then active order. -/
def freeNeighbours (x : Slot) : List Slot :=
  let (r, s, c) := x
  let ns := neighbours r
  [(r, s, c), (r, s, !c), (ns.1, s, c), (ns.2.1, s, c), (ns.2.2, s, c)]

/-- The transverse flip. -/
def across (x : Slot) : Slot := (x.1, !x.2.1, x.2.2)

/-- All local neighbours in the other parity bank. -/
def localNeighbours (x : Slot) : List Slot := across x :: freeNeighbours x

/-- Count occupied local neighbours in the other parity bank. -/
def localDegree (occupied : Occupancy) (x : Slot) : ℕ :=
  (localNeighbours x).countP (atSlot occupied)

/-- Ambient geometry required for the two-bank screen. The free and
transverse colour fields label chosen vertices by their side. -/
structure Geometry (chosen opposite colour : Occupancy) : Prop where
  exclusive : ∀ r c d, chosen r false c = true → chosen r true d = true → False
  oppositeDegree : ∀ x, atSlot opposite x = true → localDegree chosen x ≤ 3
  chosenDegree : ∀ x, atSlot chosen x = true → localDegree opposite x ≤ 3
  freeColour : ∀ x y, atSlot opposite x = true → y ∈ freeNeighbours x →
    atSlot chosen y = true → atSlot colour x = x.2.1
  acrossColour : ∀ x, atSlot opposite x = true → atSlot chosen (across x) = true →
    atSlot colour x = !x.2.1
  square : ∀ x y u v, x ≠ y → u ≠ v → atSlot opposite x = true →
    atSlot opposite y = true → atSlot chosen u = true → atSlot chosen v = true →
    u ∈ localNeighbours x → u ∈ localNeighbours y →
    v ∈ localNeighbours x → v ∈ localNeighbours y → False

private def slices : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

private def slots : List Slot :=
  slices.flatMap fun r => [(r, false, false), (r, false, true), (r, true, false), (r, true, true)]

private theorem slots_nodup : slots.Nodup := by decide +kernel

private theorem neighbours_nodup : ∀ x : Slot, (localNeighbours x).Nodup := by decide +kernel

/-- Number of occupied slots on one transverse side. -/
def bankCount (occupied : Occupancy) (s : Bool) : ℕ :=
  slots.countP fun x => atSlot occupied x && (x.2.1 == s)

/-- Count formula in the coordinates of the five-cube bridge. -/
theorem bankCount_eq_sum (occupied : Occupancy) (s : Bool) :
    bankCount occupied s = ∑ r : Fin 8, sideCount occupied r s := by
  cases s <;>
    simp [bankCount, slots, slices, atSlot, List.countP_cons, sideCount, bit,
      Fin.sum_univ_succ] <;> omega

private def eligible (chosen : Occupancy) (x : Slot) : Bool :=
  decide (localDegree chosen x ≤ 3) &&
    (!atSlot chosen (across x) || !(freeNeighbours x).any (atSlot chosen))

private theorem eligible_of_occupied {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour) {x : Slot} (hx : atSlot opposite x = true) :
    eligible chosen x = true := by
  unfold eligible
  rw [decide_eq_true (h.oppositeDegree x hx), Bool.true_and]
  cases ha : atSlot chosen (across x) with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨y, hy, hc⟩ := List.any_eq_true.mp he
    have hs := (h.freeColour x y hx hy hc).symm.trans (h.acrossColour x hx ha)
    cases x.2.1 <;> simp_all

private inductive Slice where
  | empty | leftFirst | leftSecond | leftBoth | rightFirst | rightSecond | rightBoth
  deriving DecidableEq

private def Slice.present : Slice → Bool → Bool → Bool
  | .empty, _, _ => false
  | .leftFirst, s, c => !s && !c
  | .leftSecond, s, c => !s && c
  | .leftBoth, s, _ => !s
  | .rightFirst, s, c => s && !c
  | .rightSecond, s, c => s && c
  | .rightBoth, s, _ => s

private def Slice.size : Slice → ℕ
  | .empty => 0
  | .leftBoth | .rightBoth => 2
  | _ => 1

private theorem Slice.size_le (a : Slice) : a.size ≤ 2 := by cases a <;> decide

private theorem Slice.size_eq (a : Slice) :
    a.size = sideCount (fun _ => a.present) 0 false + sideCount (fun _ => a.present) 0 true := by
  cases a <;> decide

private def sliceOptions : List Slice :=
  [.empty, .leftFirst, .leftSecond, .leftBoth, .rightFirst, .rightSecond, .rightBoth]

private theorem mem_sliceOptions (a : Slice) : a ∈ sliceOptions := by cases a <;> decide

private def readSlice (chosen : Occupancy) (r : Fin 8) : Slice :=
  if chosen r false false then
    if chosen r false true then .leftBoth else .leftFirst
  else if chosen r false true then .leftSecond
  else if chosen r true false then
    if chosen r true true then .rightBoth else .rightFirst
  else if chosen r true true then .rightSecond else .empty

private theorem readSlice_present {chosen : Occupancy} (r : Fin 8)
    (hex : ∀ c d, chosen r false c = true → chosen r true d = true → False)
    (s c : Bool) : (readSlice chosen r).present s c = chosen r s c := by
  have h00 := hex false false
  have h01 := hex false true
  have h10 := hex true false
  have h11 := hex true true
  clear hex
  cases s <;> cases c <;> simp only [readSlice] <;>
    (generalize chosen r false false = a at *;
     generalize chosen r false true = b at *;
     generalize chosen r true false = x at *;
     generalize chosen r true true = y at *;
     cases a <;> cases b <;> cases x <;> cases y <;> simp_all [Slice.present])

private def profiles : ℕ → ℕ → List (List Slice)
  | 0, remain => if remain == 0 then [[]] else []
  | n + 1, remain =>
    if 2 * (n + 1) < remain then [] else
      sliceOptions.flatMap fun a =>
        if a.size ≤ remain then (profiles n (remain - a.size)).map (a :: ·) else []

private theorem profile_size_le (p : List Slice) : (p.map Slice.size).sum ≤ 2 * p.length := by
  induction p with
  | nil => decide
  | cons a p ih =>
    have := a.size_le
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem mem_profiles (p : List Slice) : p ∈ profiles p.length (p.map Slice.size).sum := by
  induction p with
  | nil => simp [profiles]
  | cons a p ih =>
    have hb := profile_size_le (a :: p)
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hb ⊢
    simp only [profiles, Nat.not_lt_of_ge hb, ite_false]
    refine List.mem_flatMap.mpr ⟨a, mem_sliceOptions a, ?_⟩
    rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨p, ih, rfl⟩

private def decode (p : List Slice) : Occupancy :=
  fun r => (p[r.val]?.getD .empty).present

private theorem decode_profile {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour) :
    decode (slices.map (readSlice chosen)) = chosen := by
  funext r s c
  rw [← readSlice_present r (h.exclusive r) s c]
  fin_cases r <;> rfl

private theorem profile_total {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour) :
    ((slices.map (readSlice chosen)).map Slice.size).sum =
      bankCount chosen false + bankCount chosen true := by
  rw [bankCount_eq_sum, bankCount_eq_sum, ← Finset.sum_add_distrib]
  simp [slices, Slice.size_eq, readSlice_present _ (h.exclusive _),
    sideCount, bit, Fin.sum_univ_succ]

private def starsFor : ℕ → List Slot
  | 2647247 => [(4, false, true)]
  | 2648276 => [(4, false, true), (2, true, true)]
  | 2654303 => [(2, false, true)]
  | 2704724 => [(2, false, true), (4, true, true)]
  | 2848805 => [(4, false, true)]
  | 2849834 => [(4, false, true), (1, true, true)]
  | 2855987 => [(1, false, true)]
  | 2881733 => [(2, false, true)]
  | 2881859 => [(1, false, true)]
  | 2882412 => [(0, false, false)]
  | 2882496 => [(0, false, false)]
  | 2887200 => [(0, false, false)]
  | 2900255 => [(4, false, true)]
  | 2917062 => [(4, false, false)]
  | 2932154 => [(2, false, true), (1, true, true)]
  | 2933183 => [(2, false, true)]
  | 2933526 => [(2, false, false)]
  | 2933862 => [(0, false, false)]
  | 3001223 => [(4, false, true)]
  | 3057671 => [(2, false, true)]
  | 3118872 => [(4, false, false)]
  | 3175320 => [(2, false, false)]
  | 3208934 => [(1, false, true), (4, true, true)]
  | 3234806 => [(1, false, true), (2, true, true)]
  | 3235835 => [(1, false, true)]
  | 3236178 => [(1, false, false)]
  | 3236472 => [(0, false, false)]
  | 3259355 => [(1, false, true)]
  | 3276162 => [(1, false, false)]
  | 3290568 => [(0, false, false)]
  | 5117750 => [(2, false, true), (2, false, false)]
  | 5118926 => [(4, false, true), (4, false, false)]
  | 5175374 => [(2, false, true), (2, false, false)]
  | 5176550 => [(2, true, true)]
  | 5319560 => [(1, false, true), (1, false, false)]
  | 5320610 => [(4, false, true), (4, false, false)]
  | 5359544 => [(1, false, true), (1, false, false)]
  | 5371031 => [(4, false, true)]
  | 5387838 => [(4, false, false)]
  | 5409986 => [(2, false, true), (2, false, false)]
  | 5411015 => [(2, false, true)]
  | 5411358 => [(2, false, false)]
  | 5471873 => [(4, false, true)]
  | 5528321 => [(2, false, true)]
  | 5589522 => [(4, false, false)]
  | 5645970 => [(2, false, false)]
  | 5679710 => [(1, false, true), (1, false, false)]
  | 5680760 => [(1, true, true)]
  | 5712638 => [(1, false, true), (1, false, false)]
  | 5713667 => [(1, false, true)]
  | 5714010 => [(1, false, false)]
  | 5730131 => [(1, false, true)]
  | 5746938 => [(1, false, false)]
  | 5757438 => [(0, false, false)]
  | 5757522 => [(0, false, false)]
  | 5762226 => [(0, false, false)]
  | 5762394 => [(4, true, true)]
  | 5763080 => [(1, true, true)]
  | 5764746 => [(2, true, true)]
  | 5764788 => [(1, true, true)]
  | _ => []

private def Slice.code : Slice → ℕ
  | .empty => 0
  | .leftFirst => 1
  | .leftSecond => 2
  | .leftBoth => 3
  | .rightFirst => 4
  | .rightSecond => 5
  | .rightBoth => 6

private def profileCode (p : List Slice) : ℕ :=
  p.foldr (fun a n => a.code + 7 * n) 0

private def cell (x : Slot) : Fin 8 × Bool := (x.1, x.2.1)

private def cellCap (chosen : Occupancy) (a : Fin 8 × Bool) : ℕ :=
  if chosen a.1 a.2 false && chosen a.1 a.2 true then 1 else 2

private def localSet (x : Slot) : Finset Slot := (localNeighbours x).toFinset

private def selected (occ : Occupancy) : Finset Slot := slots.toFinset.filter (fun x => atSlot occ x = true)

private theorem slot_mem : ∀ x : Slot, x ∈ slots := by decide +kernel

private theorem selected_mem {occ : Occupancy} {x : Slot} :
    x ∈ selected occ ↔ atSlot occ x = true := by
  simp [selected, slot_mem]

private theorem opposite_cell_cap {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour) (a : Fin 8 × Bool) :
    ((selected opposite).filter fun x => cell x = a).card ≤ cellCap chosen a := by
  obtain ⟨r,s⟩ := a
  let T := (selected opposite).filter fun x => cell x = (r,s)
  let x : Slot := (r,s,false)
  let y : Slot := (r,s,true)
  have hxy : x ≠ y := by simp [x,y]
  have hs : T ⊆ {x,y} := by
    rintro ⟨u,t,v⟩ hz
    have he := (Finset.mem_filter.mp hz).2
    simp only [cell, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    cases v <;> simp [x,y]
  have htwo := Finset.card_le_card hs
  rw [Finset.card_pair hxy] at htwo
  change T.card ≤ if chosen r s false && chosen r s true then 1 else 2
  split
  · rename_i hboth
    apply Nat.le_of_not_gt
    intro hbad
    have hcard : ({x,y} : Finset Slot).card ≤ T.card := by rw [Finset.card_pair hxy]; omega
    have he := Finset.eq_of_subset_of_card_le hs hcard
    have hx : x ∈ T := he.symm ▸ (by simp : x ∈ ({x,y} : Finset Slot))
    have hy : y ∈ T := he.symm ▸ (by simp : y ∈ ({x,y} : Finset Slot))
    have hxb := selected_mem.mp (Finset.mem_filter.mp hx).1
    have hyb := selected_mem.mp (Finset.mem_filter.mp hy).1
    have ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hboth
    exact h.square x y x y hxy hxy hxb hyb h0 h1
      (by simp [x,localNeighbours,freeNeighbours]) (by simp [x,y,localNeighbours,freeNeighbours])
      (by simp [x,y,localNeighbours,freeNeighbours]) (by simp [y,localNeighbours,freeNeighbours])
  · exact htwo

private theorem local_card_eq_degree (opp : Occupancy) (x : Slot) :
    (selected opp ∩ localSet x).card = localDegree opp x := by
  have he : selected opp ∩ localSet x = (localSet x).filter (fun u => atSlot opp u = true) := by
    ext u
    simp [selected_mem, and_comm]
  rw [he]
  exact List.Nodup.card_eq_countP (P := fun u => atSlot opp u = true) (neighbours_nodup x)

private theorem selected_card (occ : Occupancy) :
    (selected occ).card = bankCount occ false + bankCount occ true := by
  let s := slots.filter (atSlot occ)
  have h₁ : (selected occ).card = s.length := by
    rw [show selected occ = s.toFinset from (List.toFinset_filter _ _).symm]
    exact List.toFinset_card_of_nodup (slots_nodup.filter _)
  have h₂ := List.length_eq_countP_add_countP (fun x : Slot => !x.2.1) (l := s)
  rw [h₁, h₂]
  congr 1 <;> simp [s, bankCount, List.countP_filter, Bool.and_comm]

private def admissible (chosen : Occupancy) : Finset Slot := slots.toFinset.filter (fun x => eligible chosen x = true)

private def bound (chosen : Occupancy) (stars : Finset Slot) : ℕ :=
  let rest := admissible chosen \ stars.biUnion localSet
  stars.card * 3 + ∑ a : Fin 8 × Bool,
    min (cellCap chosen a) ((rest.filter fun x => cell x = a).card)

private theorem bound_sound {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour) (stars : Finset Slot)
    (hX : ∀ x ∈ stars, atSlot chosen x = true) :
    bankCount opposite false + bankCount opposite true ≤ bound chosen stars := by
  have he : selected opposite ⊆ admissible chosen := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (slot_mem x),
      eligible_of_occupied h (selected_mem.mp hx)⟩
  rw [← selected_card]
  exact Q9OppositeStarBound.card_le_degree_add_residual
    (selected opposite) (admissible chosen) stars localSet cell (cellCap chosen) 3 he
    (fun x hx => (local_card_eq_degree _ _).trans_le (h.chosenDegree x (hX x hx)))
    (opposite_cell_cap h)

private def checked (p : List Slice) : Bool :=
  let chosen := decode p
  let k := min (bankCount chosen false) (bankCount chosen true)
  if k == 0 then true else
    let stars := starsFor (profileCode p)
    stars.all (atSlot chosen) && decide (bound chosen stars.toFinset ≤ max 14 (17-k))

private theorem checked_sound {p : List Slice} {opposite colour : Occupancy}
    (h : Geometry (decode p) opposite colour) (hc : checked p = true)
    (ht : bankCount (decode p) false + bankCount (decode p) true = 14)
    (hl : 0 < bankCount (decode p) false) (hr : 0 < bankCount (decode p) true)
    (hm : 15 ≤ bankCount opposite false + bankCount opposite true) :
    12 ≤ max (bankCount (decode p) false) (bankCount (decode p) true) ∧
      bankCount opposite false + bankCount opposite true ≤ 16 := by
  let chosen := decode p
  let k := min (bankCount chosen false) (bankCount chosen true)
  have hk : k ≠ 0 := Nat.ne_of_gt (lt_min hl hr)
  let stars := starsFor (profileCode p)
  change (if k == 0 then true else
    stars.all (atSlot chosen) && decide (bound chosen stars.toFinset ≤ max 14 (17-k))) = true at hc
  have hs : stars.all (atSlot chosen) = true ∧ bound chosen stars.toFinset ≤ max 14 (17-k) := by
    simpa only [show (k == 0) = false by simp [hk], Bool.false_eq_true, ite_false,
      Bool.and_eq_true, decide_eq_true_eq] using hc
  have hb := (bound_sound h stars.toFinset (fun x hx =>
    List.all_eq_true.mp hs.1 x (List.mem_toFinset.mp hx))).trans hs.2
  have hk' : k ≤ 2 := by omega
  change bankCount chosen false + bankCount chosen true = 14 at ht
  have hbalance : k + max (bankCount chosen false) (bankCount chosen true) = 14 := by
    dsimp [k]
    omega
  change 12 ≤ max (bankCount chosen false) (bankCount chosen true) ∧ _
  exact ⟨by omega, by omega⟩

/-- An even translation in the six cube coordinates is an XOR shift of slots. -/
private def shift (key x : Slot) : Slot :=
  (⟨(key.1.val ^^^ x.1.val) % 8, Nat.mod_lt _ (by decide)⟩,
    key.2.1 ^^ x.2.1, key.2.2 ^^ x.2.2)

private theorem shift_involution : ∀ (key x : Slot), shift key (shift key x) = x := by
  decide +kernel

private theorem shift_origin : ∀ (r : Fin 8) (s c t d : Bool),
    shift (r, s, c) (0, t, d) = (r, s ^^ t, c ^^ d) := by decide +kernel

private theorem shift_free : ∀ (key x : Slot),
    freeNeighbours (shift key x) = (freeNeighbours x).map (shift key) := by decide +kernel

private theorem shift_across : ∀ (key x : Slot), across (shift key x) = shift key (across x) := by
  decide +kernel

private theorem shift_slots : ∀ key : Slot, (slots.map (shift key)).Perm slots := by decide +kernel

private def pull (key : Slot) (occ : Occupancy) : Occupancy :=
  fun r s c => atSlot occ (shift key (r, s, c))

private def pullColour (key : Slot) (occ : Occupancy) : Occupancy :=
  fun r s c => key.2.1 ^^ pull key occ r s c

private theorem degree_pull (key x : Slot) (occ : Occupancy) :
    localDegree (pull key occ) x = localDegree occ (shift key x) := by
  simp only [localDegree, localNeighbours, shift_across, shift_free, ← List.map_cons,
    List.countP_map]
  rfl

private theorem bankCount_pull (key : Slot) (occ : Occupancy) (s : Bool) :
    bankCount (pull key occ) s = bankCount occ (key.2.1 ^^ s) := by
  unfold bankCount
  rw [← (shift_slots key).countP_eq (fun x => atSlot occ x && (x.2.1 == (key.2.1 ^^ s))),
    List.countP_map]
  congr 1
  funext x
  obtain ⟨r, t, c⟩ := x
  rcases key with ⟨u, b, d⟩
  cases b <;> cases t <;> cases s <;> rfl

private theorem pull_geometry {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour) (key : Slot) :
    Geometry (pull key chosen) (pull key opposite) (pullColour key colour) := by
  constructor
  · intro r c d hl hr
    change atSlot chosen (shift key (r, false, c)) = true at hl
    change atSlot chosen (shift key (r, true, d)) = true at hr
    rcases key with ⟨u, b, k⟩
    cases b
    · exact h.exclusive _ _ _ hl hr
    · exact h.exclusive _ _ _ hr hl
  · intro x hx
    rw [degree_pull]
    exact h.oppositeDegree _ hx
  · intro x hx
    rw [degree_pull]
    exact h.chosenDegree _ hx
  · intro x y hx hy hu
    have hm : shift key y ∈ freeNeighbours (shift key x) := by
      rw [shift_free]
      exact List.mem_map.mpr ⟨y, hy, rfl⟩
    have hc := h.freeColour (shift key x) (shift key y) hx hm hu
    change (key.2.1 ^^ atSlot colour (shift key x)) = x.2.1
    rw [hc]
    change (key.2.1 ^^ (key.2.1 ^^ x.2.1)) = x.2.1
    cases key.2.1 <;> cases x.2.1 <;> rfl
  · intro x hx hu
    have hm : atSlot chosen (across (shift key x)) = true := by
      rw [shift_across]
      exact hu
    have hc := h.acrossColour (shift key x) hx hm
    change (key.2.1 ^^ atSlot colour (shift key x)) = !x.2.1
    rw [hc]
    change (key.2.1 ^^ !(key.2.1 ^^ x.2.1)) = !x.2.1
    cases key.2.1 <;> cases x.2.1 <;> rfl
  · intro x y u v hxy huv hx hy hu hv hux huy hvx hvy
    have hinj : Function.Injective (shift key) := fun a b hab => by
      simpa only [shift_involution] using congrArg (shift key) hab
    have hm {a b : Slot} (ha : a ∈ localNeighbours b) :
        shift key a ∈ localNeighbours (shift key b) := by
      simp only [localNeighbours, shift_across, shift_free, ← List.map_cons]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    exact h.square _ _ _ _ (fun he => hxy (hinj he)) (fun he => huv (hinj he))
      hx hy hu hv (hm hux) (hm huy) (hm hvx) (hm hvy)

private theorem defective_root {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour)
    (hfourteen : bankCount chosen false + bankCount chosen true = 14) :
    ∃ key, readSlice (pull key chosen) 0 ∈ [Slice.empty, Slice.leftFirst] := by
  have hd : ∃ r, (readSlice chosen r).size ≠ 2 := by
    by_contra! hall
    have ht := (profile_total h).trans hfourteen
    simp [slices, hall] at ht
  obtain ⟨r, hr⟩ := hd
  have hs (a : Slice) (ha : a.size ≠ 2) :
      ∃ s c, readSlice (fun _ t d => a.present (s ^^ t) (c ^^ d)) 0 ∈
        [Slice.empty, Slice.leftFirst] := by
    revert ha
    cases a <;> decide +kernel
  obtain ⟨s, c, hc⟩ := hs _ hr
  refine ⟨(r, s, c), ?_⟩
  have hs (t d : Bool) :
      pull (r, s, c) chosen 0 t d = (readSlice chosen r).present (s ^^ t) (c ^^ d) := by
    simp only [pull, shift_origin, atSlot]
    exact (readSlice_present r (h.exclusive r) _ _).symm
  have hread (w w' : Occupancy) (he : ∀ t d, w 0 t d = w' 0 t d) :
      readSlice w 0 = readSlice w' 0 := by
    simp only [readSlice, he]
  rw [hread _ (fun _ t d => (readSlice chosen r).present (s ^^ t) (c ^^ d)) hs]
  exact hc

-- A deficient slice at the origin is empty or a singleton on the left.
-- Fix two more slices so each kernel reduction uses a short profile list.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Each prefix below computes a closed finite search.
private theorem normalized_checked (a b c : Slice) (ha : a ∈ [Slice.empty, Slice.leftFirst]) :
    ((profiles 5 (14 - a.size - b.size - c.size)).map
      (fun tail => a :: b :: c :: tail)).all checked = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> cases b <;> cases c <;> decide +kernel

private theorem of_normalized_root {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour)
    (hroot : readSlice chosen 0 ∈ [Slice.empty, Slice.leftFirst])
    (hfourteen : bankCount chosen false + bankCount chosen true = 14)
    (hleft : 0 < bankCount chosen false) (hright : 0 < bankCount chosen true)
    (hcap : ∀ s, bankCount chosen s + bankCount opposite s ≤ 17)
    (hodd : 15 ≤ bankCount opposite false + bankCount opposite true) :
    12 ≤ max (bankCount chosen false) (bankCount chosen true) ∧
      bankCount opposite false + bankCount opposite true ≤ 16 := by
  let a := readSlice chosen 0
  let b := readSlice chosen 1
  let c := readSlice chosen 2
  let tail := [3, 4, 5, 6, 7].map (readSlice chosen)
  let p := slices.map (readSlice chosen)
  have hp : p = a :: b :: c :: tail := rfl
  have hlen : tail.length = 5 := rfl
  have htotal := (profile_total h).trans hfourteen
  change (p.map Slice.size).sum = 14 at htotal
  rw [hp] at htotal
  simp only [List.map_cons, List.sum_cons] at htotal
  have hrem : (tail.map Slice.size).sum = 14 - a.size - b.size - c.size := by omega
  have hm := mem_profiles tail
  rw [hlen, hrem] at hm
  have hc : checked p = true := List.all_eq_true.mp (normalized_checked a b c hroot) p
    (List.mem_map.mpr ⟨tail, hm, hp.symm⟩)
  have hd : decode p = chosen := decode_profile h
  rw [← hd] at h hleft hright hcap ⊢
  rw [← hd] at hfourteen
  exact checked_sound h hc hfourteen hleft hright hodd

/-- The fourteen-slot bound for an opposite pure edge with both chosen
banks nonempty. Each entire fibre contains at most seventeen selected
points, and the two opposite banks contain at least fifteen in all. -/
theorem fourteen_local_screen {chosen opposite colour : Occupancy}
    (h : Geometry chosen opposite colour)
    (hfourteen : bankCount chosen false + bankCount chosen true = 14)
    (hleft : 0 < bankCount chosen false) (hright : 0 < bankCount chosen true)
    (hcap : ∀ s, bankCount chosen s + bankCount opposite s ≤ 17)
    (hodd : 15 ≤ bankCount opposite false + bankCount opposite true) :
    12 ≤ max (bankCount chosen false) (bankCount chosen true) ∧
      bankCount opposite false + bankCount opposite true ≤ 16 := by
  obtain ⟨key, hroot⟩ := defective_root h hfourteen
  have he (s : Bool) := bankCount_pull key chosen s
  have ho (s : Bool) := bankCount_pull key opposite s
  have hc := of_normalized_root (pull_geometry h key) hroot
  rcases key with ⟨r, side, corner⟩
  cases side
  · simp only [he, ho, Bool.false_xor] at hc
    exact hc hfourteen hleft hright hcap hodd
  · simp only [he, ho, Bool.true_xor, Bool.not_false, Bool.not_true] at hc
    rw [Nat.add_comm (bankCount chosen true) (bankCount chosen false),
      Nat.max_comm (bankCount chosen true) (bankCount chosen false),
      Nat.add_comm (bankCount opposite true) (bankCount opposite false)] at hc
    exact hc hfourteen hright hleft (fun s => hcap (!s)) hodd

#print axioms fourteen_local_screen

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenLocalScreen
