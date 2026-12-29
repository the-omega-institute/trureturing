/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.six_axis_cutoff_six; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.certificateData; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.six_axis_cutoff_six
   digest: The one-exception physical floor gap has period four at odd radii greater than six on six bilateral axes. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison
import Batteries.Tactic.OpenPrivate
/-! The six-axis one-exception cutoff follows from two endpoint progressions. -/

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open MembershipParityFill IntervalRowFiber IntervalGroupedScore GroupedFillTick

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix

open private weighted_sum_le_of_prefix_dominance upsets list_coverage from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.FiveAxisFirstOddComparison
open private pop6 realBounds gridBounds gap_of_scores slopeIntercept points priceAt sides
  pairLines selectedLine selected_prices_sound priceLines endpointCheck progression progression_sound from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisEndpointArithmetic

private def decode (mask : ℕ) : Finset (Fin 6) :=
  univ.filter fun i => mask.testBit i.val

private def prefixCount (mask stop : ℕ) : ℕ :=
  ((List.range stop).filter mask.testBit).length

private def bit (mask i : ℕ) : ℤ :=
  if mask.testBit i then 1 else 0

private theorem prefix_exact : ∀ (mask : Fin 64) (stop : Fin 7),
    (∑ i ∈ range stop.val, bit mask.val i) = (prefixCount mask.val stop.val : ℤ) := by
  decide +kernel

private def extended (w : Fin 6 → ℕ) (i : ℕ) : ℤ :=
  if hi : i < 6 then w ⟨i, hi⟩ else 0

private theorem score_exact (w : Fin 6 → ℕ) (a : ℕ) :
    (∑ i ∈ range 6, extended w i * bit a i) = (∑ j ∈ decode a, w j : ℕ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => extended w i * bit a i) 6]
  simp only [decode, sum_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : a.testBit i.val = true <;> simp [extended, bit, i.isLt, h]

private theorem wins_monotone (w : Fin 6 → ℕ) (ordered : Antitone w) (a b : Fin 64)
    (prefixLe : ∀ j : Fin 7, prefixCount a.val j.val ≤ prefixCount b.val j.val) :
    (∑ i ∈ decode a.val, w i) ≤ ∑ i ∈ decode b.val, w i := by
  let f := extended w
  have allPrefix (j : Fin 7) :
      ∑ i ∈ range j.val, bit a.val i ≤ ∑ i ∈ range j.val, bit b.val i := by
    simpa only [prefix_exact, Int.ofNat_le] using
      (show ((prefixCount a.val j.val : ℕ) : ℤ) ≤ (prefixCount b.val j.val : ℕ) by
        exact_mod_cast prefixLe j)
  have compare := weighted_sum_le_of_prefix_dominance 6 f (bit a.val) (bit b.val)
    (by intro i hi; simp [f, extended, hi]) (fun i hi => by
      have h₁ : i < 6 := by omega
      have h₂ : i + 1 < 6 := by omega
      simpa only [f, extended, dite_eq_left h₁, dite_eq_left h₂, Int.ofNat_le] using
        ordered (show (⟨i, h₁⟩ : Fin 6) ≤ ⟨i + 1, h₂⟩ by exact Nat.le_succ i))
    (fun k hk => allPrefix ⟨k, by omega⟩)
  simpa only [f, score_exact, Int.ofNat_le] using compare

private def dominates (a b : ℕ) : Bool :=
  (List.range 7).all fun i =>
    decide (((List.range i).filter a.testBit).length ≤ ((List.range i).filter b.testBit).length)

def certificateData := upsets dominates 64 (List.range 64) []


private def encode (s : Finset (Fin 6)) : ℕ := ∑ i ∈ s, 2^i.val

private theorem encode_lt : ∀ s : Finset (Fin 6), encode s < 64 := by decide +kernel
private theorem decode_encode : ∀ s : Finset (Fin 6), decode (encode s) = s := by decide +kernel

private theorem encode_decode : ∀ n : Fin 64, encode (decode n.val) = n.val := by
  decide +kernel

private theorem submask_iff_subset : ∀ a b : Fin 64,
    (a.val &&& b.val = a.val) ↔ decode a.val ⊆ decode b.val := by decide +kernel

private theorem pop_six_eq_card : ∀ a : Fin 64, pop6 a.val = (decode a.val).card := by
  decide +kernel

private theorem intersection_mask : ∀ (a b : Fin 64),
    decode (a.val &&& b.val) = decode a.val ∩ decode b.val := by
  decide +kernel

private theorem complement_union_mask : ∀ (a b : Fin 64),
    decode (63 ^^^ (a.val ||| b.val)) = (decode a.val ∪ decode b.val)ᶜ := by
  decide +kernel

private def minimalRows (family : List ℕ) : List ℕ :=
  family.filter fun a => !(family.any fun b => b != a && b &&& a == b)

private theorem minimal_mask_iff {family : List ℕ} (within : ∀ a ∈ family, a < 64)
    (a : Fin 64) :
    a.val ∈ minimalRows family ↔
      a.val ∈ family ∧ ∀ b ∈ family, decode b ⊆ decode a.val → b = a.val := by
  constructor
  · intro h
    have h' := List.mem_filter.mp h
    refine ⟨h'.1, fun b hb hba => ?_⟩
    by_contra different
    have incl := (submask_iff_subset ⟨b, within b hb⟩ a).mpr hba
    have bad : (family.any fun b => b != a.val && b &&& a.val == b) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [different, incl]⟩
    simp [minimalRows, bad] at h
  · rintro ⟨ha, hmin⟩
    apply List.mem_filter.mpr
    refine ⟨ha, ?_⟩
    have good : (family.any fun b => b != a.val && b &&& a.val == b) = false := by
      apply List.any_eq_false.mpr
      intro b hb
      by_cases inc : b &&& a.val = b
      · have equal := hmin b hb ((submask_iff_subset ⟨b, within b hb⟩ a).mp inc)
        simp [equal]
      · simp [inc]
    change (!(family.any fun b => b != a.val && b &&& a.val == b)) = true
    rw [good]
    rfl


/-- The minimal masks of a complete winning - family inventory represent
exactly the reduced antichain cover. -/
private theorem antichain_eq_minimal_masks (M : Finset (Finset (Fin 6))) (family : List ℕ)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin 6))))
    (within : ∀ a ∈ family, a < 64)
    (winning : ∀ a : Fin 64, a.val ∈ family ↔ ∃ U ∈ M, U ⊆ decode a.val) :
    M = ((minimalRows family).map decode).toFinset := by
  ext S
  constructor
  · intro hS
    let a : Fin 64 := ⟨encode S, encode_lt S⟩
    have same : decode a = S := decode_encode S
    have memWin : a.val ∈ family := (winning a).mpr ⟨S, hS, by rw [same]⟩
    have minimal : a.val ∈ minimalRows family := (minimal_mask_iff within a).mpr
      ⟨memWin, fun b hb hbS => ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.val, minimal, same⟩)
    let b' : Fin 64 := ⟨b, within b hb⟩
    obtain ⟨T, hT, hTb⟩ := (winning b').mp hb
    have hTS : T ⊆ S := (hTb.trans hbS).trans (by rw [same])
    have equal : T = S := by_contra fun ne => anti hT hS ne hTS
    have both : decode b = S := le_antisymm (by simpa only [same] using hbS) (equal ▸ hTb)
    exact (encode_decode b').symm.trans (congrArg encode both)
  · intro hS
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    have bounded : a < 64 := within a (List.mem_filter.mp ha).1
    let a' : Fin 64 := ⟨a, bounded⟩
    have min := (minimal_mask_iff within a').mp ha
    obtain ⟨U, hU, inc⟩ := (winning a').mp min.1
    let b : Fin 64 := ⟨encode U, encode_lt U⟩
    have bU : decode b = U := decode_encode U
    have hb : b.val ∈ family := (winning b).mpr ⟨U, hU, by rw [bU]⟩
    have same : b.val = a'.val := min.2 b.val hb (by simpa only [bU] using inc)
    have eq : U = decode a := bU.symm.trans (congrArg decode same)
    exact eq ▸ hU


private theorem inventory_bounded (dom : ℕ → ℕ → Bool) (fuel : ℕ)
    (pending included : List ℕ) (hP : ∀ a ∈ pending, a < 64)
    (hI : ∀ a ∈ included, a < 64) :
    ∀ family ∈ upsets dom fuel pending included, ∀ a ∈ family, a < 64 := by
  induction fuel generalizing pending included with
  | zero =>
    intro family hF
    have eq : family = included := by simpa [upsets] using hF
    rwa [eq]
  | succ fuel ih =>
    cases pending with
    | nil =>
      intro family hF
      have eq : family = included := by simpa [upsets] using hF
      rwa [eq]
    | cons pivot rest =>
      intro family hF
      have boundedRest : ∀ b ∈ rest, b < 64 :=
        fun b hb => hP b (List.mem_cons_of_mem pivot hb)
      rcases List.mem_append.mp (show family ∈ _ ++ _ from hF) with positive | negative
      · refine ih _ _ (fun b hb => boundedRest b (List.mem_filter.mp hb).1)
          (fun b hb => ?_) family positive
        simp only [List.mem_cons, List.mem_append, List.mem_filter] at hb
        rcases hb with (rfl | ⟨hmem, _⟩) | old
        · exact hP _ (by simp)
        · exact boundedRest _ hmem
        · exact hI _ old
      · exact ih _ _ (fun b hb => boundedRest b (List.mem_filter.mp hb).1) hI family negative

private theorem family_bounded {family : List ℕ} (membership : family ∈ certificateData) :
    ∀ a ∈ family, a < 64 :=
  inventory_bounded _ _ _ _ (fun _ h => List.mem_range.mp h) (by simp) family membership

/-- Every threshold antichain with nonincreasing weights is recovered
as the minimal masks of an enumerated prefix dominance upset. -/
private theorem sorted_cover_in_inventory (M : Finset (Finset (Fin 6)))
    (w : Fin 6 → ℕ) (q : ℕ)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin 6))))
    (ordered : Antitone w)
    (represents : ∀ S, (∃ U ∈ M, U ⊆ S) ↔ q ≤ ∑ i ∈ S, w i) :
    ∃ family ∈ certificateData, M = ((minimalRows family).map decode).toFinset := by
  let wins (a : ℕ) : Prop := a < 64 ∧ q ≤ ∑ i ∈ decode a, w i
  let chosen (a : ℕ) : Bool := decide (a < 64 ∧ q ≤ ∑ i ∈ decode a, w i)
  have closed (a b : ℕ) (ha : a < 64) (hb : b < 64) (h : dominates a b = true)
      (won : wins a) : wins b := by
    have prefixes (j : Fin 7) : prefixCount a j.val ≤ prefixCount b j.val :=
      of_decide_eq_true (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
    exact ⟨hb, won.2.trans (wins_monotone w ordered ⟨a, ha⟩ ⟨b, hb⟩ prefixes)⟩
  let restricted (a b : ℕ) : Bool := decide (a < 64 ∧ b < 64) && dominates a b
  have closed' (a b : ℕ) (h : restricted a b = true) : wins a → wins b := by
    have hs := Bool.and_eq_true_iff.mp h
    have bounds : a < 64 ∧ b < 64 := of_decide_eq_true hs.1
    exact closed a b bounds.1 bounds.2 hs.2
  have diff (a b : ℕ) (h : restricted a b = true) (ha : chosen a = true) : chosen b = true :=
    decide_eq_true (closed' a b h (of_decide_eq_true ha))
  obtain ⟨family, member, exactFamily⟩ := list_coverage restricted chosen diff 64 (List.range 64) []
    (by simp) (by simp) fun a ha => Or.inl (List.mem_range.mpr (of_decide_eq_true ha : wins a).1)
  have same (fuel : ℕ) (pending chosen : List ℕ) (bounded : ∀ b ∈ pending, b < 64) :
      upsets restricted fuel pending chosen = upsets dominates fuel pending chosen := by
    induction fuel generalizing pending chosen with
    | zero => simp [upsets]
    | succ fuel ih =>
      cases pending with
      | nil => simp [upsets]
      | cons a xs =>
        have ha : a < 64 := bounded _ (by simp)
        have tail (b : ℕ) (hb : b ∈ xs) : b < 64 := bounded _ (List.mem_cons_of_mem _ hb)
        have left : xs.filter (restricted a) = xs.filter (dominates a) :=
          List.filter_congr (fun b hb => by simp [restricted, ha, tail b hb])
        have remainLeft : (xs.filter fun b => !restricted a b) =
            (xs.filter fun b => !dominates a b) :=
          List.filter_congr (fun b hb => by simp [restricted, ha, tail b hb])
        have remainRight : (xs.filter fun b => !restricted b a) =
            (xs.filter fun b => !dominates b a) :=
          List.filter_congr (fun b hb => by simp [restricted, ha, tail b hb])
        simp only [upsets, left, remainLeft, remainRight]
        rw [ih _ _ (fun b hb => tail _ (List.mem_filter.mp hb).1),
          ih _ _ (fun b hb => tail _ (List.mem_filter.mp hb).1)]
  have enumerated : family ∈ certificateData := by
    rw [same _ _ _ (fun _ h => List.mem_range.mp h)] at member
    exact member
  exact ⟨family, enumerated, antichain_eq_minimal_masks M family anti (family_bounded enumerated)
    (fun a => (exactFamily a).trans (by simpa [chosen, wins, a.isLt] using (represents (decode a)).symm))⟩

private def bitRows (rows : List ℕ) (i j : Fin 6) : Bool :=
  rows.all fun a => a.testBit i.val == a.testBit j.val

private theorem finite_pattern_exact (rows : List ℕ) (M : Finset (Finset (Fin 6)))
    (complete : M = (rows.map decode).toFinset) (i j : Fin 6) :
    bitRows rows i j = true ↔ mask M i = mask M j := by
  constructor
  · intro same
    ext S
    simp only [mask, mem_filter]
    constructor
    · rintro ⟨hS, hi⟩
      refine ⟨hS, ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (by simpa [complete] using hS)
      have bits : a.testBit i.val = a.testBit j.val :=
        beq_iff_eq.mp (List.all_eq_true.mp same a ha)
      simpa [decode, ← bits] using hi
    · rintro ⟨hS, hj⟩
      refine ⟨hS, ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (by simpa [complete] using hS)
      have bits : a.testBit i.val = a.testBit j.val :=
        beq_iff_eq.mp (List.all_eq_true.mp same a ha)
      simpa [decode, bits] using hj
  · intro same
    apply List.all_eq_true.mpr
    intro a ha
    apply beq_iff_eq.mpr
    have hS : decode a ∈ M := by simp [complete, List.mem_map_of_mem ha]
    have eq := Finset.ext_iff.mp same (decode a)
    simp only [mask, mem_filter, hS, true_and] at eq
    simpa [decode] using eq


private def value (r : ℕ) (x y : Bool) : ℤ := if x && y then r else if !x && !y then -1 else 0

private def ordinaryAxes {k : ℕ} (M : Finset (Finset (Fin k))) (exception : ↥(groups M)) :
    Finset (Fin k) := univ.filter fun i => mask M i ≠ exception.val

private theorem regular_groups_as_axis_sum {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (r : ℕ) (exception : ↥(groups M)) (a b : Fin (m + 1)) :
    (∑ g : {g : ↥(groups M) // g ≠ exception},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows a g.val)
        (groupMember rows b g.val)) =
    ∑ i ∈ ordinaryAxes M exception,
      value r (decide (i ∈ (rows a).val)) (decide (i ∈ (rows b).val)) := by
  classical
  let signed (g : Finset (Finset (Fin k))) : ℤ :=
    value r (decide ((rows a).val ∈ g)) (decide ((rows b).val ∈ g))
  have inGroup (i : Fin k) : mask M i ∈ groups M := mem_image_of_mem _ (mem_univ i)
  have term (i : Fin k) :
      value r (decide (i ∈ (rows a).val)) (decide (i ∈ (rows b).val)) =
      signed (mask M i) := by
    simp [signed, mask, (rows a).property, (rows b).property]
  simp_rw [term]
  have map_in (i : Fin k) (hi : i ∈ ordinaryAxes M exception) :
      mask M i ∈ (groups M).erase exception.val :=
    mem_erase.mpr ⟨(mem_filter.mp hi).2, inGroup i⟩
  rw [← Finset.sum_fiberwise_of_maps_to map_in]
  have fibre (W : Finset (Finset (Fin k))) (hW : W ∈ (groups M).erase exception.val) :
      (ordinaryAxes M exception).filter (fun i => mask M i = W) = axesAt M W := by
    have ne := (mem_erase.mp hW).1
    ext i
    simp only [ordinaryAxes, axesAt, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.symm ▸ ne, h⟩⟩
  have sumPoint (W : Finset (Finset (Fin k))) (hW : W ∈ (groups M).erase exception.val) :
      (∑ i ∈ (ordinaryAxes M exception).filter (fun i => mask M i = W), signed (mask M i)) =
        ((axesAt M W).card : ℤ) * signed W := by
    rw [fibre W hW]
    exact (sum_congr rfl fun i hi =>
      congrArg signed (mem_filter.mp hi).2).trans (by rw [sum_const, nsmul_eq_mul]; rfl)
  rw [show (∑ g : {g : ↥(groups M) // g ≠ exception},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows a g.val)
        (groupMember rows b g.val)) =
      ∑ W ∈ (groups M).erase exception.val, ((axesAt M W).card : ℤ) * signed W by
    let f (W : Finset (Finset (Fin k))) : ℤ := ((axesAt M W).card : ℤ) * signed W
    have h (W : Finset (Finset (Fin k))) :
        W ∈ (groups M).erase exception.val ↔ ∃ g : ↥(groups M),
          ∃ (_ : g ≠ exception), g.val = W := by
      constructor
      · intro h
        exact ⟨⟨W, (mem_erase.mp h).2⟩, fun eq => (mem_erase.mp h).1
          (congrArg Subtype.val eq), rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact mem_erase.mpr ⟨fun eq => hg (Subtype.ext eq), g.property⟩
    let fset := (groups M).erase exception.val
    let embedding : {g : ↥(groups M) // g ≠ exception} ↪ Finset (Finset (Fin k)) :=
      ⟨fun g => g.val.val, fun x y eq => Subtype.ext (Subtype.ext eq)⟩
    have enumerates : Finset.univ.map embedding = fset := by
      ext W
      rw [mem_map, h]
      constructor
      · rintro ⟨g, _, hg⟩
        exact ⟨g.val, g.property, hg⟩
      · rintro ⟨g, hg, eq⟩
        exact ⟨⟨g, hg⟩, mem_univ _, eq⟩
    change _ = ∑ W ∈ fset, f W
    rw [← enumerates, Finset.sum_map]
    rfl]
  exact sum_congr rfl (fun W hW => (sumPoint W hW).symm)

private def axes : List ℕ := List.range 6

private def samePattern (rows : List ℕ) (a b : ℕ) : Bool :=
  rows.all fun row => row.testBit a == row.testBit b

private theorem allBits (i : Fin 6) : (63 : ℕ).testBit i.val = true := by
  fin_cases i <;> decide

private def groupMask (rows : List ℕ) (axis : ℕ) : ℕ :=
  axes.foldl (fun acc i => if samePattern rows axis i then acc ||| (1 <<< i) else acc) 0

private theorem testBit_fold (p : ℕ → Bool) (xs : List ℕ) (acc i : ℕ) :
    (xs.foldl (fun n j => if p j then n ||| (1 <<< j) else n) acc).testBit i =
      (acc.testBit i || xs.any (fun j => p j && (j == i))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p j = true
    · simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc, beq_eq_decide]
    · simp [h]

private theorem groupMask_bit (rows : List ℕ) (axis : ℕ) (i : Fin 6) :
    (groupMask rows axis).testBit i.val = samePattern rows axis i.val := by
  rw [groupMask, testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq]
  exact ⟨fun ⟨j, _, hp, eq⟩ => eq ▸ hp, fun h => ⟨i.val, List.mem_range.mpr i.isLt, h, rfl⟩⟩

private theorem groupMask_lt (rows : List ℕ) (axis : ℕ) : groupMask rows axis < 64 := by
  apply Nat.lt_pow_two_of_testBit (n := 6)
  intro i hi
  rw [groupMask, testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply List.any_eq_false.mpr
  intro j hj
  have hj' : j < 6 := List.mem_range.mp hj
  have ne : j ≠ i := by omega
  simp [ne]

private theorem ordinaryMask_lt (rows : List ℕ) (axis : Fin 6) :
    (63 ^^^ groupMask rows axis.val) < 63 := by
  let ex := groupMask rows axis.val
  have bound : (63 ^^^ ex) < 2^6 :=
    Nat.xor_lt_two_pow (by decide) (groupMask_lt rows axis.val)
  have hx : ex.testBit axis.val = true := by
    rw [groupMask_bit]
    simp [samePattern]
  have lacks : (63 ^^^ ex).testBit axis.val = false := by
    rw [Nat.testBit_xor, hx, allBits axis]
    rfl
  have has := allBits axis
  have ne : (63 ^^^ ex) ≠ 63 := fun eq => by rw [eq, has] at lacks; contradiction
  change 63 ^^^ ex < 63
  omega

private theorem ordinary_group_masks (rows : List ℕ) (M : Finset (Finset (Fin 6)))
    (full : M = (rows.map decode).toFinset) (axis : Fin 6) (ex : ↥(groups M))
    (pattern : mask M axis = ex.val) :
    decode (groupMask rows axis.val) = axesAt M ex.val ∧
    decode (63 ^^^ groupMask rows axis.val) = ordinaryAxes M ex := by
  have bits (i : Fin 6) : (groupMask rows axis.val).testBit i.val = true ↔ mask M i = ex.val := by
    rw [groupMask_bit, ← pattern]
    exact (finite_pattern_exact rows M full axis i).trans eq_comm
  constructor
  · ext i
    exact (by simpa [decode, axesAt] using bits i)
  · ext i
    simp only [decode, ordinaryAxes, mem_filter, mem_univ, true_and, Nat.testBit_xor, allBits i]
    cases h : (groupMask rows axis.val).testBit i.val <;> simpa [h] using not_congr (bits i)

private theorem member_bit {m : ℕ} (M : Finset (Finset (Fin 6))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (axis : Fin 6) (pattern : mask M axis = ex.val) (j : Fin (m + 1))
    (a : ℕ) (decodes : decode a = (rows j).val) :
    groupMember rows j ex = a.testBit axis.val := by
  unfold groupMember
  rw [← pattern, ← decodes]
  have h : decode a ∈ M := decodes.symm ▸ (rows j).property
  simp only [mask, mem_filter, h, true_and]
  simp [decode]

private theorem regular_axis_formula {m : ℕ}
    (M : Finset (Finset (Fin 6))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (r : ℕ) (regular a b : Fin 64) (i j : Fin (m + 1))
    (axes_eq : decode regular = ordinaryAxes M ex)
    (ai : decode a = (rows i).val) (bj : decode b = (rows j).val) :
    (∑ g : {g : ↥(groups M) // g ≠ ex},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows i g.val)
        (groupMember rows j g.val)) =
    (pop6 (regular.val &&& a.val &&& b.val) : ℤ) * r -
      (pop6 (regular.val &&& (63 ^^^ (a.val ||| b.val))) : ℤ) := by
  have b₁ : regular.val &&& a.val &&& b.val < 64 := Nat.and_le_right.trans_lt b.isLt
  have b₂ : regular.val &&& (63 ^^^ (a.val ||| b.val)) < 64 :=
    Nat.and_le_left.trans_lt regular.isLt
  have b₃ : regular.val &&& a.val < 64 := Nat.and_le_left.trans_lt regular.isLt
  have b₄ : (63 ^^^ (a.val ||| b.val)) < 64 :=
    Nat.xor_lt_two_pow (n := 6) (by decide) (Nat.or_lt_two_pow a.isLt b.isLt)
  have card₁ : pop6 (regular.val &&& a.val &&& b.val) =
      ((ordinaryAxes M ex ∩ (rows i).val) ∩ (rows j).val).card := by
    rw [pop_six_eq_card ⟨_, b₁⟩, intersection_mask ⟨_, b₃⟩ b, intersection_mask regular a,
      axes_eq, ai, bj]
  have card₂ : pop6 (regular.val &&& (63 ^^^ (a.val ||| b.val))) =
      (ordinaryAxes M ex ∩ ((rows i).val ∪ (rows j).val)ᶜ).card := by
    rw [pop_six_eq_card ⟨_, b₂⟩, intersection_mask regular ⟨_, b₄⟩, complement_union_mask a b,
      axes_eq, ai, bj]
  rw [regular_groups_as_axis_sum M rows r ex i j, card₁, card₂]
  let reg := ordinaryAxes M ex
  have part₁ : (reg ∩ (rows i).val) ∩ (rows j).val =
      reg.filter (fun axis => axis ∈ (rows i).val ∧ axis ∈ (rows j).val) := by
    ext axis
    simp
  have part₂ : reg ∩ ((rows i).val ∪ (rows j).val)ᶜ =
      reg.filter (fun axis => axis ∉ (rows i).val ∧ axis ∉ (rows j).val) := by
    ext axis
    simp
  change _ = (((reg ∩ (rows i).val) ∩ (rows j).val).card : ℤ) * r -
    ((reg ∩ ((rows i).val ∪ (rows j).val)ᶜ).card : ℤ)
  rw [part₁, part₂]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro axis _
  by_cases ai' : axis ∈ (rows i).val <;> by_cases bj' : axis ∈ (rows j).val <;>
    simp [value, ai', bj']

private theorem real_score (size r l n h m : ℤ)
    (least : IsLeast (Set.range (realBounds size r l n h)) m) :
    min (n : ℝ) (min (l - size : ℝ) (min (h + size * r : ℝ) ((l + h : ℝ) / 2))) =
      (m : ℝ) / 2 := by
  have below (i : Fin 4) : m ≤ realBounds size r l n h i := least.2 ⟨i, rfl⟩
  have p₀ : m ≤ 2 * n := below 0
  have p₁ : m ≤ 2 * (l - size) := below 1
  have p₂ : m ≤ 2 * (h + size * r) := below 2
  have p₃ : m ≤ l + h := below 3
  apply le_antisymm
  · obtain ⟨i, hi⟩ := least.1
    fin_cases i <;> simp [realBounds] at hi
    · subst m
      exact (min_le_left _ _).trans (by push_cast; linarith)
    · subst m
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by push_cast; linarith))
    · subst m
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by push_cast; linarith)))
    · subst m
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (by push_cast; linarith)))
  · apply le_min
    · linarith [show (m : ℝ) ≤ 2 * n by exact_mod_cast p₀]
    · apply le_min
      · linarith [show (m : ℝ) ≤ 2 * (l - size) by exact_mod_cast p₁]
      · apply le_min
        · linarith [show (m : ℝ) ≤ 2 * (h + size * r) by exact_mod_cast p₂]
        · linarith [show (m : ℝ) ≤ l + h by exact_mod_cast p₃]

private def integerScore (size cap l n h : ℤ) : ℤ :=
  min (n / 2) (min ((l - size) / 2) (min ((h + size) / 2 + cap) (((l - size) / 2 + (h + size) / 2) / 2)))

private theorem integer_score_iff (size cap l n h z : ℤ) :
    z ≤ integerScore size cap l n h ↔ ∀ i, 2 * z ≤ gridBounds size cap l n h i := by
  simp [integerScore, gridBounds, Fin.forall_fin_succ]
  omega

private theorem grid_score (size cap : ℤ) (l n h : Fin 2 → ℤ) (z : ℤ)
    (greatest : IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ gridBounds size cap (l e) (n e) (h e) i} z) :
    max (integerScore size cap (l 0) (n 0) (h 0))
        (integerScore size cap (l 1) (n 1) (h 1)) = z := by
  have bound (e : Fin 2) : integerScore size cap (l e) (n e) (h e) ≤ z :=
    greatest.2 ⟨e, (integer_score_iff ..).mp le_rfl⟩
  apply le_antisymm (max_le (bound 0) (bound 1))
  obtain ⟨e, ok⟩ := greatest.1
  have wins := (integer_score_iff ..).mpr ok
  fin_cases e
  · exact wins.trans (le_max_left _ _)
  · exact wins.trans (le_max_right _ _)

private def valid (family : List ℕ) : Bool :=
  let rows := minimalRows family
  axes.all fun axis =>
    if rows.any (fun a => a.testBit axis) && rows.any (fun a => !a.testBit axis) then
      let exceptional := groupMask rows axis
      let size : ℤ := pop6 exceptional
      let real := priceLines rows axis exceptional 0
      let grid₀ := priceLines rows axis exceptional 1
      let grid₁ := priceLines rows axis exceptional 2
      endpointCheck size 7 59 real grid₀ grid₁ && endpointCheck size 9 58 real grid₀ grid₁
    else true

open GroupedRounding.OneExceptionOptima GroupedRounding.SixAxisAbsolutePairOptima
open GroupedRounding.FiniteOddRadiusOnset

set_option maxHeartbeats 1000000 in
private theorem pair_minimum_to_grouped {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (masks : List ℕ) (bounded : ∀ a ∈ masks, a < 64) (full : M = (masks.map decode).toFinset)
    (axis : Fin 6) (ex : ↥(groups M)) (pattern : mask M axis = ex.val)
    (radius layer : ℕ) (i : Fin 3) (both : ∀ b : Bool, ∃ a ∈ masks, a.testBit axis.val = b)
    (large : 7 ≤ radius) :
    let cost (j k : Fin (m + 1)) : ℝ :=
      (if layer = 0 then regularPrice M rows radius ex j k
       else gridPrice M rows radius ex (layer - 1 : ℕ) j k : ℤ)
    let lines := pairLines masks axis.val (63 ^^^ groupMask masks axis.val) layer i
    IsLeast (pairCostsWithBits cost (fun j => groupMember rows j ex) (sides i).1 (sides i).2)
      (priceAt radius (selectedLine lines) : ℝ) := by
  intro cost lines
  let ordinary := 63 ^^^ groupMask masks axis.val
  have ordLt : ordinary < 63 := ordinaryMask_lt masks axis
  have ax := (ordinary_group_masks masks M full axis ex pattern).2
  have prices (a b : ℕ) (ha : a ∈ masks) (hb : b ∈ masks)
      (j k : Fin (m + 1)) (aj : decode a = (rows j).val) (bk : decode b = (rows k).val) :
      cost j k = (priceAt radius (slopeIntercept ordinary a b layer) : ℤ) := by
    let A : Fin 64 := ⟨a, bounded a ha⟩
    let B : Fin 64 := ⟨b, bounded b hb⟩
    have raw := regular_axis_formula M rows ex radius
      ⟨ordinary, ordLt.trans (by decide)⟩ A B j k ax aj bk
    have base : regularPrice M rows radius ex j k =
        (pop6 (ordinary &&& a &&& b) : ℤ) * radius -
          (pop6 (ordinary &&& (63 ^^^ (a ||| b))) : ℤ) := raw
    have cA : pop6 a = (rows j).val.card := (pop_six_eq_card A).trans (congrArg Finset.card aj)
    have cB : pop6 b = (rows k).val.card := (pop_six_eq_card B).trans (congrArg Finset.card bk)
    have parity (n : ℕ) (nonzero : layer ≠ 0) :
        (((n + layer - 1) % 2 : ℕ) : ℤ) = ((n : ℤ) - (layer - 1 : ℕ)) % 2 := by omega
    apply congrArg (fun x : ℤ => (x : ℝ))
    by_cases zero : layer = 0
    · simp only [zero, ↓reduceIte, priceAt, slopeIntercept, sub_zero]
      exact base
    · simp only [zero, ↓reduceIte, gridPrice, priceAt, slopeIntercept, base, parity _ zero, cA, cB]
      ring
  have pick := selected_prices_sound masks axis.val ordinary layer i both ordLt radius large
  have represents (r : ℝ) :
      r ∈ pairCostsWithBits cost (fun j => groupMember rows j ex) (sides i).1 (sides i).2 ↔
        ∃ line ∈ lines, r = (priceAt radius line : ℤ) := by
    constructor
    · rintro ⟨j, k, js, ks, rfl⟩
      have rowmem (j' : Fin (m + 1)) : (rows j').val ∈ (masks.map decode).toFinset :=
        full ▸ (rows j').property
      obtain ⟨a, ha, aj⟩ := List.mem_map.mp (List.mem_toFinset.mp (rowmem j))
      obtain ⟨b, hb, bk⟩ := List.mem_map.mp (List.mem_toFinset.mp (rowmem k))
      have ja := member_bit M rows ex axis pattern j a aj
      have kb := member_bit M rows ex axis pattern k b bk
      have occurs : (a, b) ∈ points masks axis.val (sides i).1 (sides i).2 := by
        simp only [points, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map]
        exact ⟨a, ⟨ha, ja.symm.trans js⟩, b, ⟨hb, kb.symm.trans ks⟩, rfl⟩
      exact ⟨slopeIntercept ordinary a b layer, List.mem_map_of_mem occurs, prices a b ha hb j k aj bk⟩
    · rintro ⟨line, hLine, rfl⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hLine
      simp only [points, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map] at hab
      obtain ⟨a', ⟨ha, abit⟩, b', ⟨hb, bbit⟩, eq⟩ := hab
      cases eq
      have inCover (a : ℕ) (ha : a ∈ masks) : decode a ∈ M := by
        rw [full]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem ha)
      obtain ⟨j, aj⟩ := complete ⟨decode a, inCover a ha⟩
      obtain ⟨k, bk⟩ := complete ⟨decode b, inCover b hb⟩
      have aj' : decode a = (rows j).val := (congrArg Subtype.val aj).symm
      have bk' : decode b = (rows k).val := (congrArg Subtype.val bk).symm
      refine ⟨j, k, (member_bit M rows ex axis pattern j a aj').trans abit,
        (member_bit M rows ex axis pattern k b bk').trans bbit, (prices a b ha hb j k aj' bk').symm⟩
  refine ⟨(represents _).mpr ?_, ?_⟩
  · obtain ⟨chosen, mem, eq⟩ := pick.1
    exact ⟨chosen, mem, congrArg (fun x : ℤ => (x : ℝ)) eq⟩
  · intro p hp
    obtain ⟨line, hL, rfl⟩ := (represents p).mp hp
    have le := pick.2 (show priceAt radius line ∈ _ from ⟨line, hL, rfl⟩)
    exact_mod_cast le

set_option maxHeartbeats 1000000 in
private theorem checked_optima_to_floorGap {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (masks : List ℕ) (bounded : ∀ a ∈ masks, a < 64) (full : M = (masks.map decode).toFinset)
    (axis : Fin 6) (ex : ↥(groups M)) (pattern : mask M axis = ex.val)
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (both : ∀ b : Bool, ∃ a ∈ masks, a.testBit axis.val = b)
    (radius : ℕ) (large : 7 ≤ radius) (odd : radius % 2 = 1) :
    let exceptional := groupMask masks axis.val
    let size : ℤ := pop6 exceptional
    let line layer i := selectedLine (pairLines masks axis.val (63 ^^^ exceptional) layer i)
    let re i := priceAt radius (line 0 i)
    let gr (e : Fin 2) i := priceAt radius (line (e.val + 1) i)
    let a := realBounds size radius (re 0) (re 1) (re 2)
    let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
    ∀ real grid : ℤ, IsLeast (Set.range a) real →
      IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} grid →
      floorGap M rows radius = (real - 4 * grid) / 4 := by
  intro exceptional size line re gr a b real grid realLeast gridGreatest
  have sizeNat : pop6 exceptional = (axesAt M ex.val).card :=
    (pop_six_eq_card ⟨exceptional, groupMask_lt masks axis.val⟩).trans
      (congrArg Finset.card (ordinary_group_masks masks M full axis ex pattern).1)
  have sizeEq : size = (axesAt M ex.val).card := congrArg (fun n : ℕ => (n : ℤ)) sizeNat
  have capEq : groupCapacity radius ex = size * ((radius / 2 : ℕ) : ℤ) := by
    simp [groupCapacity, sizeEq]
  have cert (layer : ℕ) (side : Fin 3) :=
    pair_minimum_to_grouped M rows complete masks bounded full axis ex pattern radius layer side both large
  have rc₀ := cert 0 0
  have rc₁ := cert 0 1
  have rc₂ := cert 0 2
  obtain ⟨l, n, h, hl, hn, hh, realMax⟩ := root_free_real_optimum M rows radius odd ex regular varies
  have lr : l = (re 0 : ℝ) := hl.unique rc₀
  have nr : n = (re 1 : ℝ) := hn.unique rc₁
  have hr : h = (re 2 : ℝ) := hh.unique rc₂
  have realOpt : sSup (realScores M radius rows) = (real : ℝ) / 2 := by
    rw [realMax.csSup_eq, lr, nr, hr]
    have solution := real_score size radius (re 0) (re 1) (re 2) real realLeast
    simpa only [absoluteClip, sizeEq, Int.cast_natCast] using solution
  obtain ⟨lg, ng, hg, gprices, gridOpt⟩ :=
    root_free_integer_optimum M rows radius odd complete ex regular varies
  have gcert (e : Fin 2) (side : Fin 3) :
      IsLeast (pairCostsWithBits (fun i j => (gridPrice M rows radius ex (e.val : ℤ) i j : ℝ))
        (fun j => groupMember rows j ex) (sides side).1 (sides side).2) (gr e side : ℝ) := by
    simpa only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte] using cert (e.val + 1) side
  have lg' (e : Fin 2) : lg e = gr e 0 := by exact_mod_cast (gprices e).1.unique (gcert e 0)
  have ng' (e : Fin 2) : ng e = gr e 1 := by exact_mod_cast (gprices e).2.1.unique (gcert e 1)
  have hg' (e : Fin 2) : hg e = gr e 2 := by exact_mod_cast (gprices e).2.2.unique (gcert e 2)
  have eq := grid_score size (size * (radius / 2 : ℕ))
    (fun e => gr e 0) (fun e => gr e 1) (fun e => gr e 2) grid gridGreatest
  rw [floorGap, realOpt, gridOpt]
  dsimp only [Option.getD]
  simp only [lg', ng', hg', ← sizeEq, capEq]
  change ⌊((real : ℝ) / 2 - ((2 * max
    (integerScore size (size * (radius / 2 : ℕ)) (gr 0 0) (gr 0 1) (gr 0 2))
    (integerScore size (size * (radius / 2 : ℕ)) (gr 1 0) (gr 1 1) (gr 1 2)) : ℤ) : ℝ)) / 2⌋ = _
  rw [eq, gap_of_scores]

open GroupedRounding.SortedCoverCutoff

private theorem eligible_cover_comparisons {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (family : List ℕ) (bound : ∀ a ∈ family, a < 64)
    (full : M = ((minimalRows family).map decode).toFinset) (checked : valid family = true)
    (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (radius : ℕ) (lower : 6 ≤ radius) (upper : radius < 32 * 6 + 48) (odd : radius % 2 = 1) :
    floorGap M rows (radius + 4) = floorGap M rows radius := by
  obtain ⟨axis, _, pattern⟩ := Finset.mem_image.mp ex.property
  let masks := minimalRows family
  let exceptional := groupMask masks axis.val
  have bitAt (j : Fin (m + 1)) : ∃ a ∈ masks, a.testBit axis.val = groupMember rows j ex := by
    have h : (rows j).val ∈ (masks.map decode).toFinset := full ▸ (rows j).property
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact ⟨a, ha, (member_bit M rows ex axis pattern j a eq).symm⟩
  obtain ⟨j, diff⟩ := varies
  have both (b : Bool) : ∃ a ∈ masks, a.testBit axis.val = b := by
    by_cases hb : groupMember rows 0 ex = b
    · simpa only [hb] using bitAt 0
    · have yes : groupMember rows j ex = b := by
        revert diff hb
        cases groupMember rows j ex <;> cases groupMember rows 0 ex <;> cases b <;> simp
      simpa only [yes] using bitAt j
  obtain ⟨a, ha, abit⟩ := both true
  obtain ⟨b, hb, bbit⟩ := both false
  have yes : masks.any (fun a => a.testBit axis.val) = true := List.any_eq_true.mpr ⟨a, ha, abit⟩
  have no : masks.any (fun a => !a.testBit axis.val) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [bbit]⟩
  have atAxis := List.all_eq_true.mp checked axis.val (List.mem_range.mpr axis.isLt)
  have checks :
      progression masks axis.val exceptional 7 59 = true ∧
      progression masks axis.val exceptional 9 58 = true := by
    simpa only [masks, exceptional, progression, yes, no, Bool.and_self, ↓reduceIte, Bool.and_eq_true]
      using atAxis
  have band (start steps : ℕ) (atLeast : 7 ≤ start) (startOdd : start % 2 = 1)
      (pos : 0 < steps) (checkedBand : progression masks axis.val exceptional start steps = true) :
      ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps → floorGap M rows (start + 4 * t) = gap := by
    obtain ⟨gap, values⟩ := progression_sound masks axis.val exceptional start steps pos checkedBand
    refine ⟨gap, fun t ht => ?_⟩
    obtain ⟨real, grid, rleast, igreatest, eql⟩ := values t ht
    have maskBound (a : ℕ) (ha : a ∈ masks) : a < 64 :=
      bound a (List.mem_filter.mp ha).1
    rw [checked_optima_to_floorGap M rows complete masks maskBound full axis ex pattern regular
      ⟨j, diff⟩ both (start + 4 * t) (by omega) (by omega) real grid rleast igreatest]
    exact eql
  by_cases residue : radius % 4 = 3
  · obtain ⟨gap, eq⟩ := band 7 59 (by decide) (by decide) (by decide) checks.1
    let t := (radius - 7) / 4
    have atR : radius = 7 + 4 * t := by dsimp [t]; omega
    have next : radius + 4 = 7 + 4 * (t + 1) := by omega
    rw [next, atR, eq (t + 1) (by omega), eq t (by omega)]
  · obtain ⟨gap, eq⟩ := band 9 58 (by decide) (by decide) (by decide) checks.2
    let t := (radius - 9) / 4
    have atR : radius = 9 + 4 * t := by dsimp [t]; omega
    have next : radius + 4 = 9 + 4 * (t + 1) := by omega
    rw [next, atR, eq (t + 1) (by omega), eq t (by omega)]

private theorem cutoff_of_inventory (certificate : ∀ family ∈ certificateData, valid family = true) :
    PhysicalCutoff 6 6 := by
  apply (cutoff_window_sorted_weights 6 6).mpr
  intro M m rows ex w q anti sorted represents _ _ bij regular varies r lower upper odd
  obtain ⟨family, membership, full⟩ := sorted_cover_in_inventory M w q anti sorted represents
  exact eligible_cover_comparisons M rows bij.surjective family (family_bounded membership) full
    (certificate family membership) ex regular varies r lower upper odd


/-- Combine the checked slices, with an empty remainder proving complete coverage. -/
private theorem all_of_chunks {α : Type} (xs : List α) (valid : α → Bool) (width n : ℕ)
    (tail : xs.drop (width * n) = [])
    (chunks : ∀ i < n, ((xs.drop (width * i)).take width).all valid = true) :
    xs.all valid = true := by
  induction n generalizing xs with
  | zero =>
    have empty : xs = [] := by simpa using tail
    simp [empty]
  | succ n ih =>
    have cut (i : ℕ) : (xs.drop width).drop (width * i) = xs.drop (width * (i + 1)) := by
      rw [List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have passedTail : (xs.drop width).all valid = true :=
      ih (xs.drop width) (by rwa [cut]) (fun i hi => by
        rw [cut]
        exact chunks (i + 1) (by omega))
    have first : (xs.take width).all valid = true := by simpa using chunks 0 (by omega)
    calc
      xs.all valid = ((xs.take width ++ xs.drop width).all valid) :=
        congrArg (fun ys => ys.all valid) (List.take_append_drop width xs).symm
      _ = true := by rw [List.all_append, first, passedTail]; rfl

/-- A batch has a bounded kernel reduction, independent of the other batches. -/
private def batch (i : ℕ) : Bool :=
  ((certificateData.drop (64 * i)).take 64).all valid

section
set_option maxRecDepth 4096
set_option maxHeartbeats 80000000

private theorem batch_00 : batch 0 = true := by
  decide +kernel

private theorem batch_01 : batch 1 = true := by
  decide +kernel

private theorem batch_02 : batch 2 = true := by
  decide +kernel

private theorem batch_03 : batch 3 = true := by
  decide +kernel

private theorem batch_04 : batch 4 = true := by
  decide +kernel

private theorem batch_05 : batch 5 = true := by
  decide +kernel

private theorem batch_06 : batch 6 = true := by
  decide +kernel

private theorem batch_07 : batch 7 = true := by
  decide +kernel

private theorem batch_08 : batch 8 = true := by
  decide +kernel

private theorem batch_09 : batch 9 = true := by
  decide +kernel

private theorem batch_10 : batch 10 = true := by
  decide +kernel

private theorem batch_11 : batch 11 = true := by
  decide +kernel

private theorem batch_12 : batch 12 = true := by
  decide +kernel

private theorem batch_13 : batch 13 = true := by
  decide +kernel

private theorem batch_14 : batch 14 = true := by
  decide +kernel

private theorem batch_15 : batch 15 = true := by
  decide +kernel

private theorem batch_16 : batch 16 = true := by
  decide +kernel

private theorem batch_17 : batch 17 = true := by
  decide +kernel

private theorem batch_18 : batch 18 = true := by
  decide +kernel

private theorem remainder_empty : certificateData.drop (64 * 19) = [] := by
  decide +kernel

end

private theorem batches_pass (i : Fin 19) : batch i.val = true := by
  fin_cases i
  · exact batch_00
  · exact batch_01
  · exact batch_02
  · exact batch_03
  · exact batch_04
  · exact batch_05
  · exact batch_06
  · exact batch_07
  · exact batch_08
  · exact batch_09
  · exact batch_10
  · exact batch_11
  · exact batch_12
  · exact batch_13
  · exact batch_14
  · exact batch_15
  · exact batch_16
  · exact batch_17
  · exact batch_18

/-- On six bilateral axes, a uniform cutoff of six gives period four under
the one - exception hypotheses, for every exact physical cover. -/
theorem six_axis_cutoff_six : PhysicalCutoff 6 6 := by
  apply cutoff_of_inventory
  have passed := all_of_chunks certificateData valid 64 19 remainder_empty
    (fun i hi => batches_pass ⟨i, hi⟩)
  exact List.all_eq_true.mp passed


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
