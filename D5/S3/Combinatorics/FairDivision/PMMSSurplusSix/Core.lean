/- GID: D5/S3/Combinatorics/FairDivision/PMMSSurplusSix/Core
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/FairDivision/PMMSSurplusSix/CoreD.upper_D; instance=D5/S3/Combinatorics/FairDivision/PMMSSurplusSix/CoreD.upperD00_checked
   digest: Sound upper cut-tree checks and the attaining D-core allocation. -/

import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.Core

private abbrev Good := Fin 9
private abbrev Agent := Fin 3
private abbrev Allocation := Good → Agent
private abbrev CoreCut := Good → Bool
private abbrev Rows := Agent → Good → Nat

private theorem allocation_of_partition (bundle : Agent → Good → Prop)
    (partition : ∀ g, ∃ i, bundle i g ∧ ∀ j, bundle j g → j = i) :
    ∃ f : Allocation, ∀ g i, f g = i ↔ bundle i g := by
  classical
  refine ⟨fun g => Classical.choose (partition g), ?_⟩
  intro g i
  have h := Classical.choose_spec (partition g)
  change Classical.choose (partition g) = i ↔ bundle i g
  constructor
  · intro hi
    rw [← hi]
    exact h.1
  · intro hi
    exact (h.2 i hi).symm

private def row (weights : Vector Nat 9) (g : Good) : Nat := weights[g.val]

private def rowA := row #v[10, 2, 15, 6, 8, 22, 31, 30, 32]
private def rowB := row #v[14, 2, 22, 13, 15, 27, 42, 38, 48]
private def rowC := row #v[2, 3, 5, 6, 9, 16, 18, 20, 26]
private def rowD := row #v[3, 9, 8, 13, 18, 34, 36, 44, 55]

private def coreRows (first : Good → Nat) (i : Agent) : Good → Nat :=
  if i = 0 then first else if i = 1 then rowA else rowB

private def goods : List Good := List.finRange 9

private theorem goods_complete : goods.Nodup ∧ ∀ g : Good, g ∈ goods :=
  ⟨by decide +kernel, List.mem_finRange⟩

private def sumGoods (gs : List Good) (v : Good → Nat) : Nat := (gs.map v).sum

private theorem sumGoods_mono (gs : List Good) {v w : Good → Nat} (h : ∀ g, v g ≤ w g) :
    sumGoods gs v ≤ sumGoods gs w := by
  induction gs with
  | nil => simp [sumGoods]
  | cons g gs ih =>
    simpa only [sumGoods, List.map_cons, List.sum_cons] using Nat.add_le_add (h g) ih

private theorem sumGoods_scale_add (gs : List Good) (a b : Nat) (v w : Good → Nat) :
    sumGoods gs (fun g => a * v g + b * w g) =
      a * sumGoods gs v + b * sumGoods gs w := by
  induction gs with
  | nil => simp [sumGoods]
  | cons g gs ih =>
    simp only [sumGoods, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Nat.mul_add]
    ac_rfl

private def value (w : Good → Nat) (bundle : Good → Prop) [∀ g, Decidable (bundle g)] : Nat :=
  sumGoods goods (fun g => if bundle g then w g else 0)

private def ownTerm (w : Good → Nat) (f : Allocation) (i : Agent) (g : Good) : Nat :=
  if f g = i then w g else 0

private def own (w : Good → Nat) (f : Allocation) (i : Agent) : Nat :=
  value w (fun g => f g = i)

private def unionWeight (w : Good → Nat) (f : Allocation) (i j : Agent) (g : Good) : Nat :=
  if f g = i ∨ f g = j then w g else 0

private def sideWith (w : Good → Nat) (cut : CoreCut) (side : Bool) (g : Good) : Nat :=
  if cut g = side then w g else 0

private def corePart (w : Good → Nat) (f : Allocation) (i j : Agent) (cut : CoreCut) (side : Bool) : Nat :=
  sumGoods goods (sideWith (unionWeight w f i j) cut side)

-- A positive cut excludes a strictly better ratio, even when the own value is zero.
private def Blocks (u l r : Nat) : Prop :=
  0 < l ∧ 0 < r ∧ 79 * u ≤ 78 * l ∧ 79 * u ≤ 78 * r

private def blocksCheck (u l r : Nat) : Bool :=
  decide (0 < l ∧ 0 < r ∧ 79 * u ≤ 78 * l ∧ 79 * u ≤ 78 * r)

private theorem blocks_iff_positive_min (u l r : Nat) :
    Blocks u l r ↔ 0 < min l r ∧ 79 * u ≤ 78 * min l r := by
  by_cases h : l ≤ r
  · rw [Nat.min_eq_left h]
    unfold Blocks
    omega
  · rw [Nat.min_eq_right (by omega : r ≤ l)]
    unfold Blocks
    omega

private def CoreObstructed (v : Rows) (f : Allocation) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ cut : CoreCut,
    Blocks (own (v i) f i) (corePart (v i) f i j cut true) (corePart (v i) f i j cut false)

-- The lower bound includes zero benchmarks via the same integer inequality.
private def CoreGuarantees (v : Rows) (f : Allocation) : Prop :=
  ∀ i j, i ≠ j → ∀ cut : CoreCut,
    78 * min (corePart (v i) f i j cut true) (corePart (v i) f i j cut false) ≤
      79 * own (v i) f i

private abbrev Partial := Good → Option Agent

private def Agrees (p : Partial) (f : Allocation) : Prop :=
  ∀ g i, p g = some i → f g = i

private def assign (p : Partial) (g : Good) (i : Agent) : Partial :=
  fun h => if h = g then some i else p h

private theorem agrees_assign {p : Partial} {f : Allocation} (h : Agrees p f) (g : Good) :
    Agrees (assign p g (f g)) f := by
  intro a i ha
  by_cases e : a = g
  · subst a
    simpa [assign] using ha
  · exact h a i (by simpa [assign, e] using ha)

private def worst (p : Partial) (i : Agent) : Allocation := fun g => (p g).getD i

private def knownTerm (w : Good → Nat) (p : Partial) (i j : Agent)
    (cut : CoreCut) (side : Bool) (g : Good) : Nat :=
  if (p g).isSome then sideWith (unionWeight w (worst p i) i j) cut side g else 0

private def knownPart (w : Good → Nat) (p : Partial) (i j : Agent)
    (cut : CoreCut) (side : Bool) : Nat :=
  sumGoods goods (knownTerm w p i j cut side)

private theorem knownPart_le (w : Good → Nat) {p : Partial} {f : Allocation}
    (hf : Agrees p f) (i j : Agent) (cut : CoreCut) (side : Bool) :
    knownPart w p i j cut side ≤ corePart w f i j cut side := by
  apply sumGoods_mono
  intro g
  cases hp : p g with
  | none => simp [knownTerm, hp]
  | some a => simp [knownTerm, worst, hp, sideWith, unionWeight, hf g a hp]

private theorem margin_le (w : Good → Nat) {p : Partial} {f : Allocation}
    (hf : Agrees p f) (i j : Agent) (cut : CoreCut) (side : Bool) :
    79 * own w f i + 78 * corePart w (worst p i) i j cut side ≤
      79 * own w (worst p i) i + 78 * corePart w f i j cut side := by
  change 79 * sumGoods goods (ownTerm w f i) + 78 * sumGoods goods _ ≤
    79 * sumGoods goods (ownTerm w (worst p i) i) + 78 * sumGoods goods _
  rw [← sumGoods_scale_add, ← sumGoods_scale_add]
  apply sumGoods_mono
  intro g
  cases hp : p g with
  | some a => simp [ownTerm, sideWith, unionWeight, worst, hp, hf g a hp]
  | none =>
    by_cases hi : f g = i
    · simp [ownTerm, sideWith, unionWeight, worst, hp, hi]
    · by_cases hs : cut g = side
      · by_cases hj : f g = j
        · have hji : j ≠ i := fun h => hi (hj.trans h)
          simp [ownTerm, sideWith, unionWeight, worst, hp, hs, hj, hji] <;> omega
        · simp [ownTerm, sideWith, unionWeight, worst, hp, hi, hs, hj]
          omega
      · simp [ownTerm, sideWith, worst, hp, hi, hs]

private def maskCut (mask : Nat) : CoreCut := fun g => mask.testBit g.val

inductive UpperTree where
  | witness (i j : Agent) (cutMask : Nat)
  | split (g : Good) (zero one two : UpperTree)

private def checkUpper (v : Rows) (p : Partial) : UpperTree → Bool
  | .witness i j mask =>
    let cut := maskCut mask
    let f := worst p i
    decide (i ≠ j) &&
      blocksCheck (own (v i) f i) (corePart (v i) f i j cut true) (corePart (v i) f i j cut false) &&
      decide (0 < knownPart (v i) p i j cut true ∧ 0 < knownPart (v i) p i j cut false)
  | .split g zero one two =>
    checkUpper v (assign p g 0) zero && checkUpper v (assign p g 1) one &&
      checkUpper v (assign p g 2) two

private theorem agent_cases (i : Agent) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem checkUpper_sound (v : Rows) (f : Allocation) (tree : UpperTree)
    (p : Partial) (hf : Agrees p f) (hc : checkUpper v p tree = true) : CoreObstructed v f := by
  induction tree generalizing p with
  | witness i j mask =>
    simp only [checkUpper, Bool.and_eq_true_iff, decide_eq_true_eq, blocksCheck] at hc
    obtain ⟨⟨hne, _, _, hl, hr⟩, hkl, hkr⟩ := hc
    refine ⟨i, j, hne, maskCut mask, ?_, ?_, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le hkl (knownPart_le (v i) hf i j (maskCut mask) true)
    · exact Nat.lt_of_lt_of_le hkr (knownPart_le (v i) hf i j (maskCut mask) false)
    · have hm := margin_le (v i) hf i j (maskCut mask) true
      omega
    · have hm := margin_le (v i) hf i j (maskCut mask) false
      omega
  | split g z o t ihz iho iht =>
    simp only [checkUpper, Bool.and_eq_true_iff] at hc
    have ha := agrees_assign hf g
    rcases agent_cases (f g) with h | h | h
    · exact ihz _ (h ▸ ha) hc.1.1
    · exact iho _ (h ▸ ha) hc.1.2
    · exact iht _ (h ▸ ha) hc.2

private def seed (i j : Agent) : Partial := assign (assign (fun _ => none) 8 i) 6 j

private theorem agrees_seed (f : Allocation) : Agrees (seed (f 8) (f 6)) f :=
  agrees_assign (agrees_assign (by simp [Agrees]) 8) 6

private theorem upper_from_shards (v : Rows)
    (checked : ∀ i j, ∃ tree, checkUpper v (seed i j) tree = true)
    (f : Allocation) : CoreObstructed v f := by
  obtain ⟨tree, ht⟩ := checked (f 8) (f 6)
  exact checkUpper_sound v f tree _ (agrees_seed f) ht

-- Enumerate both sides of each positive-weight good. A zero weight needs one branch.
private def cutMax (w : Good → Nat) : List Good → Nat → Nat → Nat
  | [], l, r => min l r
  | g :: gs, l, r =>
    if w g = 0 then cutMax w gs l r
    else max (cutMax w gs (l + w g) r) (cutMax w gs l (r + w g))

private theorem cutMax_ge_cut (w : Good → Nat) (cut : CoreCut) (gs : List Good) (l r : Nat) :
    min (l + sumGoods gs (sideWith w cut true)) (r + sumGoods gs (sideWith w cut false)) ≤
      cutMax w gs l r := by
  induction gs generalizing l r with
  | nil => simp [sumGoods, cutMax]
  | cons g gs ih =>
    by_cases hw : w g = 0
    · simpa [cutMax, hw, sumGoods, sideWith] using ih l r
    · cases hg : cut g with
      | false =>
        have h := Nat.le_trans (ih l (r + w g))
          (Nat.le_max_right (cutMax w gs (l + w g) r) (cutMax w gs l (r + w g)))
        simpa [cutMax, hw, sumGoods, sideWith, hg, Nat.add_assoc] using h
      | true =>
        have h := Nat.le_trans (ih (l + w g) r)
          (Nat.le_max_left (cutMax w gs (l + w g) r) (cutMax w gs l (r + w g)))
        simpa [cutMax, hw, sumGoods, sideWith, hg, Nat.add_assoc] using h

private def benchmarkBound (w : Good → Nat) (f : Allocation) (i j : Agent) : Nat :=
  cutMax (unionWeight w f i j) goods 0 0

private theorem min_part_le_benchmarkBound (w : Good → Nat) (f : Allocation) (i j : Agent)
    (cut : CoreCut) :
    min (corePart w f i j cut true) (corePart w f i j cut false) ≤ benchmarkBound w f i j := by
  simpa only [corePart, benchmarkBound, Nat.zero_add] using
    cutMax_ge_cut (unionWeight w f i j) cut goods 0 0

private def coreAllocation : Allocation := fun g =>
  if (266 : Nat).testBit g.val then 0 else if (192 : Nat).testBit g.val then 1 else 2

private theorem attaining_lower_from_pairs (v : Rows)
    (h : ∀ i j, i ≠ j → 78 * benchmarkBound (v i) coreAllocation i j ≤ 79 * own (v i) coreAllocation i) :
    CoreGuarantees v coreAllocation := by
  intro i j hne cut
  exact Nat.le_trans (Nat.mul_le_mul_left 78
    (min_part_le_benchmarkBound (v i) coreAllocation i j cut)) (h i j hne)

private theorem attaining_D : CoreGuarantees (coreRows rowD) coreAllocation := by
  apply attaining_lower_from_pairs
  intro i j h
  rcases agent_cases i with rfl | rfl | rfl <;>
    rcases agent_cases j with rfl | rfl | rfl <;> (first | exact (h rfl).elim | decide +kernel)

-- The lift supplies the two sides by separating two special goods.
private theorem special_free_two_specials {scale own left right : Nat}
    (hscale : 0 < scale) (hown : own ≤ 220 * scale)
    (hl : 224 * scale ≤ left) (hr : 224 * scale ≤ right) :
    Blocks own left right := by
  unfold Blocks
  omega

-- The lift isolates one special good and keeps the observer's bundle with an old good.
private theorem special_free_mixed {scale own old left right : Nat} (hscale : 0 < scale)
    (hcore : (own + old ≤ 105 * scale ∧ 2 * scale ≤ old) ∨
             (own + old ≤ 220 * scale ∧ 3 * scale ≤ old))
    (hl : own + old ≤ left) (hr : own + old ≤ right) :
    Blocks own left right := by
  unfold Blocks
  rcases hcore with h | h <;> omega

private theorem special_free_row_bounds :
    sumGoods goods rowC = 105 ∧ sumGoods goods rowD = 220 ∧
    (∀ g, 2 ≤ rowC g ∧ 3 ≤ rowD g) := by decide +kernel

end D5.S3.Combinatorics.FairDivision.PMMSSurplusSix.Core
