/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9DisconnectedProfileRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer inequalities for mixed-fibre receivers and the five-point free incidences. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9DisconnectedProfileCaps
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9ProfileRows

/-! Integer inequalities for mixed-fibre receivers and the five-point free incidences. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedProfileRows

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile
open Q9DisconnectedProfileCaps (Caps)
open Q9ProfileRows
open private actual_pair_mem sum_mixed_selector from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9ProfileRows

variable {K : Counts} {P : Bool → Finset Mask}

def receiverCap (n : ℕ) : ℕ :=
  if n = 1 then 9 else if n = 2 then 8 else if n = 3 then 7 else 3

theorem receiver_row (ha : Admissible K P false) (hb : Caps K P)
    (c : Bool) (p : Mask) (hp : p ∈ mixed P) :
    eval K P (.opposite (!c) p) ≤
      ∑ ab ∈ mixedPairs, (receiverCap (mixedChosenWeight c ab) : ℤ) *
        eval K P (.mix p ab.1 ab.2) := by
  have hs := sum_mixed_selector (K := K) (pure := P) p mixedPairs
    (fun ab => receiverCap (mixedChosenWeight c ab))
  have hw : mixedChosenWeight c (K.chosen false p, K.chosen true p) = K.chosen c p := by
    cases c <;> rfl
  rw [if_pos (actual_pair_mem ha p hp), hw] at hs
  have hb' : K.opposite (!c) p ≤ receiverCap (K.chosen c p) := by
    have hpos := ha.mixed_positive c p hp
    obtain ⟨h9, h8, h7, h3⟩ := hb.mixedOpposite c p hp
    have h5 : K.chosen c p ≤ 5 := by
      cases c
      · exact (ha.mixed_cap p hp).2.2.1
      · exact (ha.mixed_cap p hp).2.2.2.1
    unfold receiverCap
    split
    · exact h9
    split
    · exact h8 (by omega)
    split
    · exact h7 (by omega)
    · exact h3 (by omega) h5
  simp only [eval, value] at *
  exact_mod_cast hb'.trans_eq hs.symm

theorem mixed_five_free_rows (h : Caps K P) (c : Bool) (p : Mask) (hp : p ∈ mixed P) :
    let ab : ℕ × ℕ := if c then (1, 5) else (5, 1)
    (eval K P (.free c p) + 48 * eval K P (.mix p ab.1 ab.2) ≤
      48 + 2 * eval K P (.opposite c p)) ∧
    (2 * eval K P (.opposite c p) + 32 * eval K P (.mix p ab.1 ab.2) ≤
      32 + eval K P (.free c p)) := by
  intro ab
  simp only [eval, value]
  by_cases hpair : (ab.1, ab.2) = (K.chosen false p, K.chosen true p)
  · have h5 : K.chosen c p = 5 := by
      cases c
      · exact (congrArg Prod.fst hpair).symm
      · exact (congrArg Prod.snd hpair).symm
    have heq := h.mixedFiveFree c p hp h5
    rw [if_pos hpair]
    omega
  · rw [if_neg hpair]
    obtain ⟨_, ho, hf⟩ := h.variable_caps c p
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9DisconnectedProfileRows
