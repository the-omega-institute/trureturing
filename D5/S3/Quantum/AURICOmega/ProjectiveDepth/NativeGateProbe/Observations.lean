/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/Observations
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact projective records of native gate queries. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
import Mathlib.Tactic

/-! Projective gate readings and adaptive transcript cardinalities. -/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations

abbrev Address := Fin 8 × Fin 8

def trigramAddress (a : Address) : Side × Side := (.inr a.1, .inr a.2)

/-- Actual rational quaternion lift of the projective endpoint of a native address. -/
def endpoint (q : ℍ[ℚ]) (a : Address) : ℍ[ℚ] := probeOutput q (trigramAddress a)

def neutral : Side := .inl 0

def orderThree : Side := .inr 0

def halfTurn : Side := .inl 1

def nativeLabels : List Side :=
  (List.finRange 4).map Sum.inl ++ (List.finRange 8).map Sum.inr

def addresses : List Address := (List.finRange 8).flatMap fun a =>
  (List.finRange 8).map fun b => (a,b)

theorem mem_addresses (a : Address) : a ∈ addresses := by simp [addresses]

def outputLabel (q : Side) (a : Address) : Side :=
  let out := endpoint (projectiveHurwitz q) a
  (nativeLabels.find? fun h => sameProjectiveClass out (projectiveHurwitz h)).getD neutral

set_option maxHeartbeats 700000 in
theorem outputLabel_matches : ∀ (qa : Side × Address),
    sameProjectiveClass (endpoint (projectiveHurwitz qa.1) qa.2)
      (projectiveHurwitz (outputLabel qa.1 qa.2)) := by
  decide +kernel

def bucket (h : Side) : List Address :=
  addresses.filter fun a => outputLabel neutral a == h

def secondOutputs (h q : Side) : List Side :=
  ((bucket h).map (outputLabel q)).eraseDups

def secondFiber (h q k : Side) : List Address :=
  (bucket h).filter fun a => outputLabel q a == k

set_option maxHeartbeats 600000 in
theorem first_bucket_size : ∀ h : Side, (bucket h).length =
    if isAxisClass h then 8 else 4 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem second_output_cap (h : Side) : ∀ q : Side, (secondOutputs h q).length ≤ 4 := by
  revert h
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem axis_bucket_never_resolved : ∀ (q : Side) (a : Address),
    isAxisClass (outputLabel neutral a) →
      2 ≤ (secondFiber (outputLabel neutral a) q (outputLabel q a)).length := by
  decide +kernel

def pairRecord (q : Side) (a : Address) : Side × Side := (outputLabel neutral a, outputLabel q a)

theorem order_three_record_count :
    ((addresses.map (pairRecord orderThree)).eraseDups).length = 48 := by decide +kernel

theorem order_three_singleton_count :
    (addresses.filter (fun a =>
      (secondFiber (outputLabel neutral a) orderThree (outputLabel orderThree a)).length == 1)).length =
      32 := by decide +kernel

def threeReadings (a : Address) : (Side × Side) × Side :=
  (pairRecord orderThree a, outputLabel halfTurn a)

theorem three_readings_nodup : (addresses.map threeReadings).Nodup := by decide +kernel

theorem three_readings_injective : Function.Injective threeReadings := by
  intro a b h
  exact List.inj_on_of_nodup_map three_readings_nodup (mem_addresses a) (mem_addresses b) h

/-- The first reading selects the next input in an arbitrary deterministic strategy. -/
def adaptiveRecord (second : Side → Side) (a : Address) : Side × Side :=
  let h := outputLabel neutral a
  (h, outputLabel (second h) a)

private def bucketRecords (second : Side → Side) (h : Side) : Finset (Side × Side) :=
  ((secondOutputs h (second h)).toFinset).map
    ⟨(h, ·), fun _ _ eq => congrArg Prod.snd eq⟩

/-- Adaptive choice cannot produce more than 48 transcripts with two readings. -/
theorem adaptive_record_count_le (second : Side → Side) :
    (univ.image (adaptiveRecord second)).card ≤ 48 := by
  have contains : univ.image (adaptiveRecord second) ⊆
      (univ : Finset Side).biUnion (bucketRecords second) := by
    intro record hr
    obtain ⟨a, _, rfl⟩ := mem_image.mp hr
    let h := outputLabel neutral a
    apply mem_biUnion.mpr
    refine ⟨h, mem_univ _, mem_map.mpr ?_⟩
    refine ⟨outputLabel (second h) a, ?_, rfl⟩
    rw [List.mem_toFinset]
    apply List.mem_eraseDups.mpr
    apply List.mem_map.mpr
    exact ⟨a, List.mem_filter.mpr ⟨mem_addresses a, by simp [h]⟩, rfl⟩
  calc
    _ ≤ ((univ : Finset Side).biUnion (bucketRecords second)).card := card_le_card contains
    _ ≤ ∑ h : Side, (bucketRecords second h).card := card_biUnion_le
    _ ≤ ∑ _ : Side, 4 := by
      apply sum_le_sum
      intro h _
      rw [bucketRecords, card_map]
      exact (List.toFinset_card_le _).trans (second_output_cap h (second h))
    _ = 48 := by decide

/-- A deterministic guess recovers at most one address from each two-reading transcript. -/
theorem adaptive_correct_guesses_le (second : Side → Side) (guess : Side × Side → Address) :
    (univ.filter (fun a => guess (adaptiveRecord second a) = a)).card ≤ 48 := by
  let correct := univ.filter (fun a => guess (adaptiveRecord second a) = a)
  have inj : Set.InjOn (adaptiveRecord second) (↑correct : Set Address) := by
    intro a ha b hb hab
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    rw [← ea, ← eb, hab]
  change correct.card ≤ 48
  rw [← card_image_of_injOn inj]
  exact (card_le_card (image_subset_image (subset_univ correct))).trans
    (adaptive_record_count_le second)

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations
