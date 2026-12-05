/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtFortyReplay
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedAtFortyReplay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Record and mask soundness for the mixed-section check at forty. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixMixedData

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

abbrev AxisRecords := List (Triple × List Triple)

/-- Materialize only the totals whose componentwise bounds pass. -/
def axisRecords (sizes : Triple) (requirements : List (Triple × Triple)) : AxisRecords :=
  (totalsFor sizes).filterMap fun totals =>
    let ds := eligible requirements totals
    if bounds ds totals then some (totals, ds) else none

def checkAxes (sizes totals : Triple) (ds : List Triple) : Bool :=
  ds.all fun a => ds.all fun b => ds.all fun c =>
    let sum3 := add (add a b) c
    let d := sub totals sum3
    !le sum3 totals || !ds.contains d || minorityProfiles.contains (minorityProfile sizes.2.1 a b c d)

theorem checkSize_of_records {sizes : Triple} {reqs : List (Triple × Triple)}
    {records : AxisRecords}
    (hreq : rowRequirements sizes = reqs)
    (hrecords : axisRecords sizes reqs = records)
    (haxes : records.all (fun (totals, ds) => checkAxes sizes totals ds) = true) :
    checkSize sizes = true := by
  unfold checkSize checkCoarse
  rw [hreq]
  suffices h : (totalsFor sizes).all (checkTotals sizes reqs) = true by simp [h]
  apply List.all_eq_true.mpr
  intro totals htotals
  let ds := eligible reqs totals
  by_cases hbounds : bounds ds totals = true
  · have hmem : (totals, ds) ∈ axisRecords sizes reqs := by
      apply List.mem_filterMap.mpr
      exact ⟨totals, htotals, by simp [← show ds = eligible reqs totals from rfl, hbounds]⟩
    rw [hrecords] at hmem
    have h := List.all_eq_true.mp haxes _ hmem
    by_cases hpossible : possible ds totals = true
    · change (if !bounds ds totals || !possible ds totals then true else checkAxes sizes totals ds) = true
      simpa only [hbounds, hpossible, Bool.not_true, Bool.false_or,
        Bool.false_eq_true, ite_false] using h
    · change (if !bounds ds totals || !possible ds totals then true else _) = true
      simp [hpossible]
  · change (if !bounds ds totals || !possible ds totals then true else _) = true
    simp [hbounds]

theorem checkSizes_of_filter {sizes : List Triple}
    (h : (sizes.filter quick).all checkSize = true) : sizes.all checkSize = true := by
  apply List.all_eq_true.mpr
  intro size hsize
  by_cases hquick : quick size = true
  · exact List.all_eq_true.mp h size (List.mem_filter.mpr ⟨hsize, hquick⟩)
  · simp only [checkSize, Bool.eq_false_iff.mpr hquick, Bool.not_false, Bool.true_or]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

/-- An additive key. Collisions can only cause additional checks. -/
def axisKey (x : Triple) : Nat := x.1 + 16 * x.2.1 + 256 * x.2.2

def directionsCovered (ds : List Triple) (bits : Nat) : Bool :=
  ds.all (fun d => bits.testBit (axisKey d))

def pairsCovered (ds : List Triple) (bits : Nat) : Bool :=
  ds.all fun c => ds.all fun d => bits.testBit (axisKey (add c d))

def checkAxesWithMasks (sizes totals : Triple) (ds : List Triple)
    (directions pairs : Nat) : Bool :=
  ds.all fun a => ds.all fun b =>
    let ab := add a b
    if le ab totals && pairs.testBit (axisKey (sub totals ab)) then
      ds.all fun c =>
        let sum3 := add ab c
        let d := sub totals sum3
        !le sum3 totals || !(directions.testBit (axisKey d)) ||
          minorityProfiles.contains (minorityProfile sizes.2.1 a b c d)
    else true

theorem checkAxes_of_masks {sizes totals : Triple} {ds : List Triple}
    {directions pairs : Nat}
    (hdir : directionsCovered ds directions = true)
    (hpairs : pairsCovered ds pairs = true)
    (hcheck : checkAxesWithMasks sizes totals ds directions pairs = true) :
    checkAxes sizes totals ds = true := by
  refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb =>
    List.all_eq_true.mpr fun c hc => ?_
  let ab := add a b
  let abc := add ab c
  let d := sub totals abc
  change (!le abc totals || !ds.contains d ||
    minorityProfiles.contains (minorityProfile sizes.2.1 a b c d)) = true
  by_cases hle : le abc totals = true
  · by_cases hd : ds.contains d = true
    · have hm := List.contains_iff_mem.mp hd
      have hbit := List.all_eq_true.mp hdir d hm
      have hle' := hle
      simp only [le, abc, add, Bool.and_eq_true, decide_eq_true_eq] at hle'
      have hab : le ab totals = true := by
        simp only [le, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨Nat.le_trans (Nat.le_add_right _ _) hle'.1.1,
          Nat.le_trans (Nat.le_add_right _ _) hle'.1.2⟩, Nat.le_trans (Nat.le_add_right _ _) hle'.2⟩
      have hsum : add c d = sub totals ab := by
        simp only [d, abc, add, sub, Prod.mk.injEq]
        exact ⟨by omega, by omega, by omega⟩
      have hpair := List.all_eq_true.mp (List.all_eq_true.mp hpairs c hc) d hm
      change pairs.testBit (axisKey (add c d)) = true at hpair
      rw [hsum] at hpair
      have hbc := List.all_eq_true.mp (List.all_eq_true.mp hcheck a ha) b hb
      change (if le ab totals && pairs.testBit (axisKey (sub totals ab)) then _ else true) = true at hbc
      simp only [hab, hpair, Bool.true_and, ite_true] at hbc
      have hprofile := List.all_eq_true.mp hbc c hc
      change (!le abc totals || !directions.testBit (axisKey d) ||
        minorityProfiles.contains (minorityProfile sizes.2.1 a b c d)) = true at hprofile
      simpa only [hle, hd, hbit, Bool.not_true, Bool.false_or] using hprofile
    · simp only [Bool.eq_false_iff.mpr hd, Bool.not_false, Bool.or_true, Bool.true_or]
  · simp [hle]

abbrev MaskedRecord := Triple × List Triple × Nat × Nat

def MaskedRecord.axes (r : MaskedRecord) : Triple × List Triple := (r.1, r.2.1)

def MaskedRecord.check (sizes : Triple) (r : MaskedRecord) : Bool :=
  let (totals, ds, directions, pairs) := r
  directionsCovered ds directions && pairsCovered ds pairs &&
    checkAxesWithMasks sizes totals ds directions pairs

theorem checkSize_of_masked_records {sizes : Triple} {reqs : List (Triple × Triple)}
    {records : List MaskedRecord}
    (hreq : rowRequirements sizes = reqs)
    (hrecords : axisRecords sizes reqs = records.map MaskedRecord.axes)
    (haxes : records.all (MaskedRecord.check sizes) = true) :
    checkSize sizes = true := by
  apply checkSize_of_records hreq hrecords
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨⟨totals, ds, directions, pairs⟩, hmem, rfl⟩ := List.mem_map.mp hr
  have h := List.all_eq_true.mp haxes _ hmem
  simp only [MaskedRecord.check, Bool.and_eq_true] at h
  exact checkAxes_of_masks h.1.1 h.1.2 h.2

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
