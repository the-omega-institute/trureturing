/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27Factors
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed transverse rows give the two red modes and synchronize the blue mixed banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors

/-! The transverse factors for thirteen-pure Case 27 of Hong–Wu–Xia,
[Problem 2](https://arxiv.org/html/2610.09483v1#Thmproblem2). -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27Factors

open Finset
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport lift transverse mem_chosenSupport_iff_bankVector)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (huangRow)
open Q9ModThreeTransverseCompression (twistBanks freeTwist freeTwist_involutive)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9ThirteenCase43Factors (chosenField chosenField_ne_zero)
open Q9TransverseEdgeProfile (bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod_ne_zero from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private row compressed_rows from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase43Factors

local notation "𝔽₃" => ZMod 3

def redSupport : Finset Mask := {0, 2, 3, 4, 5, 6, 10, 12}
def blueSupport : Finset Mask := {0, 1, 3, 7, 8, 9, 11, 12, 13, 14, 15}
def mixed : Finset Mask := {0, 3, 12}

/-- The red modes in the false-prefix gauge use the coefficient at mask 3
and the negative of the coefficient at mask 12 as parameters. -/
def redMode (x y : 𝔽₃) : Mask → 𝔽₃ :=
  ![-x - y, 0, x, x, -y, -y, y - x, 0, 0, 0, x, 0, -y, 0, 0, 0]

/-- Rows 3 and 10 tie the first mode across 2, 3 and 10. Rows 5 and 12
tie the second mode across 4, 5 and 12. Exterior rows 1 and 7 give 0 and 6. -/
theorem red_factors {a : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ redSupport → a (cubeMask p) = 0)
    (he : ∀ q, huangRow a q = a q) (p : Mask) :
    a (cubeMask p) = redMode (a (cubeMask 3)) (-a (cubeMask 12)) p := by
  have h1 : a (cubeMask 0) + a (cubeMask 3) - a (cubeMask 5) = 0 := by
    simpa only [show maskFlip 1 0 = 0 from rfl, show maskFlip 1 1 = 3 from rfl,
      show maskFlip 1 2 = 5 from rfl, show maskFlip 1 3 = 9 from rfl,
      show (flipSign 0 (cubeMask 1) : 𝔽₃) = 1 by decide,
      show (flipSign 1 (cubeMask 1) : 𝔽₃) = 1 by decide,
      show (flipSign 2 (cubeMask 1) : 𝔽₃) = -1 by decide,
      hz 9 (by decide), hz 1 (by decide), mul_zero, one_mul, neg_one_mul, add_zero,
      sub_eq_add_neg] using row a he 1
  have h3 : a (cubeMask 2) = a (cubeMask 3) := by
    simpa only [show maskFlip 3 0 = 2 from rfl, show maskFlip 3 1 = 1 from rfl,
      show maskFlip 3 2 = 7 from rfl, show maskFlip 3 3 = 11 from rfl,
      show (flipSign 0 (cubeMask 3) : 𝔽₃) = 1 by decide,
      hz 1 (by decide), hz 7 (by decide), hz 11 (by decide), mul_zero, one_mul,
      add_zero] using row a he 3
  have h5 : a (cubeMask 4) = a (cubeMask 5) := by
    simpa only [show maskFlip 5 0 = 4 from rfl, show maskFlip 5 1 = 7 from rfl,
      show maskFlip 5 2 = 1 from rfl, show maskFlip 5 3 = 13 from rfl,
      show (flipSign 0 (cubeMask 5) : 𝔽₃) = 1 by decide,
      hz 7 (by decide), hz 1 (by decide), hz 13 (by decide), mul_zero, one_mul,
      add_zero] using row a he 5
  have h7 : a (cubeMask 6) + a (cubeMask 5) + a (cubeMask 3) = 0 := by
    simpa only [show maskFlip 7 0 = 6 from rfl, show maskFlip 7 1 = 5 from rfl,
      show maskFlip 7 2 = 3 from rfl, show maskFlip 7 3 = 15 from rfl,
      show (flipSign 0 (cubeMask 7) : 𝔽₃) = 1 by decide,
      show (flipSign 1 (cubeMask 7) : 𝔽₃) = 1 by decide,
      show (flipSign 2 (cubeMask 7) : 𝔽₃) = 1 by decide,
      hz 15 (by decide), hz 7 (by decide), mul_zero, one_mul, add_zero] using row a he 7
  have h10 : a (cubeMask 2) = a (cubeMask 10) := by
    simpa only [show maskFlip 10 0 = 11 from rfl, show maskFlip 10 1 = 8 from rfl,
      show maskFlip 10 2 = 14 from rfl, show maskFlip 10 3 = 2 from rfl,
      show (flipSign 3 (cubeMask 10) : 𝔽₃) = 1 by decide,
      hz 11 (by decide), hz 8 (by decide), hz 14 (by decide), mul_zero, one_mul,
      zero_add] using row a he 10
  have h12 : a (cubeMask 4) = a (cubeMask 12) := by
    simpa only [show maskFlip 12 0 = 13 from rfl, show maskFlip 12 1 = 14 from rfl,
      show maskFlip 12 2 = 8 from rfl, show maskFlip 12 3 = 4 from rfl,
      show (flipSign 3 (cubeMask 12) : 𝔽₃) = 1 by decide,
      hz 13 (by decide), hz 14 (by decide), hz 8 (by decide), mul_zero, one_mul,
      zero_add] using row a he 12
  by_cases hp : p ∈ redSupport
  · simp only [redSupport, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change a (cubeMask 0) = -a (cubeMask 3) - (-a (cubeMask 12))
      rw [← h12, h5]
      linear_combination h1
    · exact h3
    · rfl
    · exact h12.trans (neg_neg _).symm
    · exact (h5.symm.trans h12).trans (neg_neg _).symm
    · change a (cubeMask 6) = -a (cubeMask 12) - a (cubeMask 3)
      rw [← h12, h5]
      linear_combination h7
    · exact h10.symm.trans h3
    · exact (neg_neg _).symm
  · rw [hz p hp]
    fin_cases p <;> first | rfl | exact (hp (by decide)).elim

/-- Exterior rows 2 and 4 give the blue signs on the three mixed masks. -/
theorem blue_mixed_factors {a : Q 4 → 𝔽₃}
    (hz : ∀ p : Mask, p ∉ blueSupport → a (cubeMask p) = 0)
    (he : ∀ q, huangRow a q = a q) :
    a (cubeMask 3) = a (cubeMask 0) ∧ a (cubeMask 12) = -a (cubeMask 0) := by
  have h2 : a (cubeMask 3) - a (cubeMask 0) = 0 := by
    simpa only [show maskFlip 2 0 = 3 from rfl, show maskFlip 2 1 = 0 from rfl,
      show maskFlip 2 2 = 6 from rfl, show maskFlip 2 3 = 10 from rfl,
      show (flipSign 0 (cubeMask 2) : 𝔽₃) = 1 by decide,
      show (flipSign 1 (cubeMask 2) : 𝔽₃) = -1 by decide,
      hz 6 (by decide), hz 10 (by decide), hz 2 (by decide), mul_zero, one_mul,
      neg_one_mul, add_zero, sub_eq_add_neg] using row a he 2
  have h4 : a (cubeMask 0) + a (cubeMask 12) = 0 := by
    simpa only [show maskFlip 4 0 = 5 from rfl, show maskFlip 4 1 = 6 from rfl,
      show maskFlip 4 2 = 0 from rfl, show maskFlip 4 3 = 12 from rfl,
      show (flipSign 2 (cubeMask 4) : 𝔽₃) = 1 by decide,
      show (flipSign 3 (cubeMask 4) : 𝔽₃) = 1 by decide,
      hz 5 (by decide), hz 6 (by decide), hz 4 (by decide), mul_zero, one_mul,
      zero_add] using row a he 4
  exact ⟨sub_eq_zero.mp h2, by linear_combination h4⟩

private theorem twist_mixed (a : Q 4 → Q 5 → 𝔽₃) {p : Mask} (hp : p ∈ mixed) :
    twistBanks a (cubeMask p) = a (cubeMask p) := by
  have he : ∀ m ∈ mixed, cubeParity (cubeMask m) = false := by decide +kernel
  simp only [twistBanks, he p hp, Bool.false_eq_true, ite_false]

open Classical in
/-- The red chosen field is the two-mode combination on even banks and
its free involution on odd banks. -/
theorem red_chosen_fields {R : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching R σ) (hR : chosenSupport R false = redSupport.map cubeMask.toEmbedding) :
    ∃ x y : Q 5 → 𝔽₃, ∀ p : Mask,
      chosenField R σ (cubeMask p) =
        if cubeParity (cubeMask p) then freeTwist (fun u => redMode (x u) (y u) p)
        else fun u => redMode (x u) (y u) p := by
  let a := chosenField R σ
  let x : Q 5 → 𝔽₃ := a (cubeMask 3)
  let y : Q 5 → 𝔽₃ := fun u => -a (cubeMask 12) u
  refine ⟨x, y, fun p => ?_⟩
  have hfactor : twistBanks a (cubeMask p) = fun u => redMode (x u) (y u) p := by
    funext u
    obtain ⟨hz, he⟩ := compressed_rows hr hs hR u
    have h := red_factors hz he p
    change twistBanks a (cubeMask p) u =
      redMode (twistBanks a (cubeMask 3) u) (-(twistBanks a (cubeMask 12) u)) p at h
    rw [twist_mixed a (p := 3) (by decide), twist_mixed a (p := 12) (by decide)] at h
    exact h
  cases hp : cubeParity (cubeMask p) with
  | false =>
      simpa only [twistBanks, hp, Bool.false_eq_true, ite_false] using hfactor
  | true =>
      have hi := congrArg freeTwist hfactor
      simp only [twistBanks, hp, ite_true] at hi ⊢
      rw [freeTwist_involutive (a (cubeMask p))] at hi
      exact hi

open Classical in
/-- All three mixed blue banks have the same nonempty chosen support. -/
theorem blue_chosen_mask {B : Finset (Q 9)}
    (hr : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced B) (hB : chosenSupport B false = blueSupport.map cubeMask.toEmbedding) :
    ∃ f : Q 5 → 𝔽₃, f ≠ 0 ∧ ∀ p ∈ mixed, ∀ u,
      lift u (cubeMask p) ∈ bank B transverse false (cubeMask p) ↔ f u ≠ 0 := by
  obtain ⟨σ, hs⟩ := hb
  let a := chosenField B σ
  let f := a (cubeMask 0)
  have h0mem : cubeMask 0 ∈ chosenSupport B false := by
    rw [hB]
    exact mem_map.mpr ⟨0, by decide, rfl⟩
  obtain ⟨u₀, hu₀⟩ := (mem_chosenSupport_iff_bankVector hs).mp h0mem
  have hne : f ≠ 0 := by
    intro h
    exact ((bankMod_ne_zero hs false (cubeMask 0) u₀).mpr hu₀) (congrFun h u₀)
  have hfactor (u : Q 5) : a (cubeMask 3) u = f u ∧ a (cubeMask 12) u = -f u := by
    obtain ⟨hz, he⟩ := compressed_rows hr hs hB u
    have h := blue_mixed_factors hz he
    change twistBanks a (cubeMask 3) u = twistBanks a (cubeMask 0) u ∧
      twistBanks a (cubeMask 12) u = -(twistBanks a (cubeMask 0) u) at h
    rw [twist_mixed a (p := 0) (by decide), twist_mixed a (p := 3) (by decide),
      twist_mixed a (p := 12) (by decide)] at h
    exact h
  refine ⟨f, hne, fun p hp u => ?_⟩
  rw [← chosenField_ne_zero hs]
  simp only [mixed, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · rfl
  · change a (cubeMask 3) u ≠ 0 ↔ f u ≠ 0
    rw [(hfactor u).1]
  · change a (cubeMask 12) u ≠ 0 ↔ f u ≠ 0
    rw [(hfactor u).2, neg_ne_zero]

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27Factors
