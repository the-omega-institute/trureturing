/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPureNamedArithmetic
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact incidence contradictions apply to the realized named support pairs. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureArithmetic
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9FourteenPureCandidate

/-! Realize the arithmetic exclusions on the named representatives in the cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureNamedArithmetic

open Finset Q9FourteenPureOrbitCover Q9FourteenPureArithmetic
open BalancedCriticalSpectrum (Q)
open Q9FourteenPureCandidate (Candidate)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9ChosenBankTransport (chosenSupport)
open Q9FourteenPureIncidenceRows (support)

def namedRed (k : Case) : Finset Mask := redSupport (namedCase k).1 (namedCase k).2
def namedBlue (k : Case) : Finset Mask := blueSupport (namedCase k).1 (namedCase k).2

private theorem named_subset (k : Case) : (namedCase k).2 ⊆ pure (namedCase k).1 := by
  fin_cases k <;> decide +kernel

private theorem named_pure_disjoint (s : Sector) : Disjoint (pure s) (mixed s) := by
  fin_cases s <;> decide +kernel

private theorem support_eq (k : Case) :
    support (pureColours k) (emptyBanks k) false = namedBlue k ∧
    support (pureColours k) (emptyBanks k) true = namedRed k := by
  let s := (namedCase k).1
  let red := (namedCase k).2
  have hsub : red ⊆ pure s := named_subset k
  have hu : pure s \ red ∪ red = pure s := sdiff_union_of_subset hsub
  have hm : Q9EmptyBankFlow.mixed (pureColours k false ∪ pureColours k true) (emptyBanks k) =
      mixed s := by
    ext p
    change (p ∈ univ \ ((pure s \ red ∪ red) ∪ (univ \ (pure s ∪ mixed s)))) ↔ p ∈ mixed s
    rw [hu]
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    have hd : p ∈ pure s → p ∉ mixed s :=
      fun hp hm => disjoint_left.mp (named_pure_disjoint s) hp hm
    tauto
  constructor <;> rw [support, hm] <;> rfl

open Classical in
/-- The incidence equations exclude every named layout outside the six vertex-level cases. -/
theorem no_named_arithmetic {R B : Finset (Q 9)} (h : Candidate R B) {k : Case}
    (hk : k ∉ unsignedCases)
    (hR : chosenSupport R false = (namedRed k).map cubeMask.toEmbedding)
    (hB : chosenSupport B false = (namedBlue k).map cubeMask.toEmbedding) : False := by
  obtain ⟨hblue, hred⟩ := support_eq k
  have hpure : ∀ c p, p ∈ pureColours k c ↔ p ∈ support (pureColours k) (emptyBanks k) c ∧
      p ∉ support (pureColours k) (emptyBanks k) (!c) := by
    intro c p
    let s := (namedCase k).1
    let red := (namedCase k).2
    have hsub : p ∈ red → p ∈ pure s := fun hp => named_subset k hp
    have hd : p ∈ pure s → p ∉ mixed s :=
      fun hp hm => disjoint_left.mp (named_pure_disjoint s) hp hm
    cases c
    · rw [Bool.not_false, hblue, hred]
      change (p ∈ pure s \ red) ↔ p ∈ (pure s \ red) ∪ mixed s ∧ p ∉ red ∪ mixed s
      simp only [mem_sdiff, mem_union]
      tauto
    · rw [Bool.not_true, hblue, hred]
      change p ∈ red ↔ p ∈ red ∪ mixed s ∧ p ∉ (pure s \ red) ∪ mixed s
      simp only [mem_sdiff, mem_union]
      tauto
  have hempty : ∀ p, p ∈ emptyBanks k ↔ p ∉ support (pureColours k) (emptyBanks k) false ∧
      p ∉ support (pureColours k) (emptyBanks k) true := by
    intro p
    rw [hblue, hred]
    let s := (namedCase k).1
    let red := (namedCase k).2
    have hsub : p ∈ red → p ∈ pure s := fun hp => named_subset k hp
    change (p ∈ univ \ (pure s ∪ mixed s)) ↔
      p ∉ (pure s \ red) ∪ mixed s ∧ p ∉ red ∪ mixed s
    simp only [mem_sdiff, mem_union, mem_univ, true_and]
    tauto
  obtain ⟨ha, he⟩ := h.swap.profile hpure hempty (hblue.symm ▸ hB) (hred.symm ▸ hR)
  exact excludes hk _ ha he

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureNamedArithmetic
