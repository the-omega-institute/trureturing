import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneBankCapacity

/-! Two mixed banks at high occupancy force a nonzero transverse codeword
supported on one colour's pure part. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoMixedPureCircuit

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport)
open Q9IsotropicHuang (parity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseSelfDual (code pairing pairing_eq_diagonal paritySign paritySign_ne_zero code_orthogonal)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_support_card_of_singleton)
open Q9FreeTwistShellBound (card_freeTwist_le_eleven)
open Q9OppositeMixedExclusion (no_opposite_mixed)
open private chosen_card_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneBankCapacity
open private raw_sites raw_sites_nonempty cross_dist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity
open private restriction_ne_bot from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedCodeDuality
open private sites mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private bankMod from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private finrank_add_finrank_orthogonal from D5.S3.LinearAlgebra.DiagonalCodeShortening
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3

private theorem self_dual : code = (diagonalPairing paritySign).orthogonal code := by
  rw [← pairing_eq_diagonal, code_orthogonal]

private theorem finrank_code : finrank 𝔽₃ code = 8 := by
  have h := finrank_add_finrank_orthogonal
    (diagonalPairing_nondegenerate paritySign paritySign_ne_zero) code
  rw [← self_dual, Module.finrank_pi] at h
  have hc : Fintype.card (Q 4) = 16 := by decide
  rw [hc] at h
  omega

private theorem card_le_nine (S : Finset (Q 4)) (h : finrank 𝔽₃ (shorten code S) = 1) :
    S.card ≤ 9 := by
  have hz := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl
    paritySign paritySign_ne_zero code self_dual S
  rw [h, finrank_code] at hz
  omega

private theorem parity_class_size : ∀ ε : Bool,
    ((univ : Finset (Q 4)).filter fun q => cubeParity q = ε).card = 8 := by
  decide +kernel

private theorem parity_complement_size : ∀ ε : Bool,
    ((univ : Finset (Q 4)).filter fun q => cubeParity q ≠ ε).card = 8 := by
  decide +kernel

open Classical in
private theorem rank_one_of_pure_vanishing {R B : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hp : p ∈ chosenSupport R b ∩ chosenSupport B b)
    (htwo : (chosenSupport R b ∩ chosenSupport B b).card = 2)
    (hred : shorten code (chosenSupport R b \ chosenSupport B b) = ⊥)
    (hblue : shorten code (chosenSupport B b \ chosenSupport R b) = ⊥) :
    finrank 𝔽₃ (shorten code (chosenSupport R b)) = 1 ∧
      finrank 𝔽₃ (shorten code (chosenSupport B b)) = 1 := by
  classical
  let S := chosenSupport R b
  let T := chosenSupport B b
  let M := S ∩ T
  let A := shortenedRestriction code S M
  let B' := shortenedRestriction code T M
  let d := D5.S3.LinearAlgebra.DiagonalCodeShortening.restrict M paritySign
  have hA : 1 ≤ finrank 𝔽₃ A := Submodule.one_le_finrank_iff.mpr
    (restriction_ne_bot hr hR hp (mem_inter.mp hp).1)
  have hB' : 1 ≤ finrank 𝔽₃ B' := Submodule.one_le_finrank_iff.mpr
    (restriction_ne_bot hb hB hp (mem_inter.mp hp).2)
  have horth := finrank_add_finrank_orthogonal
    (diagonalPairing_nondegenerate d (fun p => paritySign_ne_zero p)) A
  rw [Module.finrank_pi, Fintype.card_coe] at horth
  have hle : finrank 𝔽₃ B' ≤ finrank 𝔽₃ ((diagonalPairing d).orthogonal A) :=
    Submodule.finrank_mono (overlap_le_orthogonal paritySign code (le_of_eq self_dual) S T)
  have hM : M.card = 2 := htwo
  have hred' : shorten code (S \ M) = ⊥ := by
    simpa [M, Finset.sdiff_inter_self_left] using hred
  have hblue' : shorten code (T \ M) = ⊥ := by
    simpa [M, inter_comm S T, Finset.sdiff_inter_self_left] using hblue
  have h1 := finrank_puncture_shorten_add_finrank_shorten_sdiff code S M
  have h2 := finrank_puncture_shorten_add_finrank_shorten_sdiff code T M
  rw [hred', finrank_bot, add_zero] at h1
  rw [hblue', finrank_bot, add_zero] at h2
  change finrank 𝔽₃ A = finrank 𝔽₃ (shorten code S) at h1
  change finrank 𝔽₃ B' = finrank 𝔽₃ (shorten code T) at h2
  have hsum : finrank 𝔽₃ A + finrank 𝔽₃ B' ≤ 2 := by
    rw [hM] at horth
    omega
  have hrankA : finrank 𝔽₃ A = 1 := by omega
  have hrankB : finrank 𝔽₃ B' = 1 := by omega
  exact ⟨h1.symm.trans hrankA, h2.symm.trans hrankB⟩

private theorem small_weight {r s u v a b c d : ℕ}
    (hr : r ≤ 8) (hs : s ≤ 8) (hopp : u + v ≤ 8)
    (h₁ : r + u ≤ 10) (h₂ : s + v ≤ 10)
    (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 11) (hd : d ≤ 11)
    (hab : 1 < a → b ≤ 2) (hba : 1 < b → a ≤ 2)
    (hapos : 0 < a) (hbpos : 0 < b)
    (hac : a = 1 → c = 5) (hbd : b = 1 → d = 5) :
    r * a + u * c + (s * b + v * d) ≤ 120 := by
  by_cases ha₁ : a = 1
  · have hred : r * a + u * c ≤ 8 + 5 * u := by rw [ha₁, hac ha₁]; omega
    have hblue := Nat.add_le_add (Nat.mul_le_mul_left s hb) (Nat.mul_le_mul_left v hd)
    omega
  by_cases hb₁ : b = 1
  · have hblue : s * b + v * d ≤ 8 + 5 * v := by rw [hb₁, hbd hb₁]; omega
    have hred := Nat.add_le_add (Nat.mul_le_mul_left r ha) (Nat.mul_le_mul_left u hc)
    omega
  have hred := Nat.add_le_add (Nat.mul_le_mul_left r (hba (by omega)))
    (Nat.mul_le_mul_left u hc)
  have hblue := Nat.add_le_add (Nat.mul_le_mul_left s (hab (by omega)))
    (Nat.mul_le_mul_left v hd)
  omega

open Classical in
/-- A pair of occupied mixed banks at a combined chosen occupancy of 129
forces a nonzero shortened code on a pure colour support. -/
theorem pure_circuit_of_two_mixed {R B : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hb : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hR : IsBalanced R) (hB : IsBalanced B)
    (hsep : ∀ x ∈ R, ∀ y ∈ B, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements R B b 2, ¬ T ⊆ univ.map free)
    (htwo : (chosenSupport R b ∩ chosenSupport B b).card = 2)
    (hbig : 129 ≤ (R.filter fun x => parity x = b).card + (B.filter fun x => parity x = b).card) :
    shorten code (chosenSupport R b \ chosenSupport B b) ≠ ⊥ ∨
      shorten code (chosenSupport B b \ chosenSupport R b) ≠ ⊥ := by
  by_contra! h
  obtain ⟨p, q, _, hpq⟩ := card_eq_two.mp htwo
  have hp : p ∈ chosenSupport R b ∩ chosenSupport B b := by simp [hpq]
  have hsame : cubeParity p = cubeParity q :=
    by_contra fun hne => no_opposite_mixed hr hb hR hB hsep hmask hne hpq
  obtain ⟨hlineR, hlineB⟩ := rank_one_of_pure_vanishing hr hb hR hB hp htwo h.1 h.2
  obtain ⟨σ, hσ⟩ := hR
  obtain ⟨τ, hτ⟩ := hB
  let S := chosenSupport R b
  let T := chosenSupport B b
  let E (U : Finset (Q 4)) := U.filter fun i => cubeParity i = cubeParity p
  let O (U : Finset (Q 4)) := U.filter fun i => cubeParity i ≠ cubeParity p
  let f := bankMod R σ b p
  let g := bankMod B τ b p
  have hf := raw_sites_nonempty hσ (mem_inter.mp hp).1
  have hg := raw_sites_nonempty hτ (mem_inter.mp hp).2
  have hd (u v : Q 5) (hu : f u ≠ 0) (hv : g v ≠ 0) : hammingDist u v = 4 :=
    cross_dist hsep hmask ((raw_sites hσ p u).mp (mem_sites.mpr hu))
      ((raw_sites hτ p v).mp (mem_sites.mpr hv))
  have hcap := Q9FiveAxisFibreCapacity.cross_distance_four_card_bound (sites f) (sites g) hf hg
    (fun u hu v hv => hd u v (mem_sites.mp hu) (mem_sites.mp hv))
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  have hft := card_freeTwist_le_eleven v (fun w hw => by
    rw [hammingDist_comm]
    exact hd w v hw (mem_sites.mp hv))
  have hgt := card_freeTwist_le_eleven u (fun w hw => hd u w (mem_sites.mp hu) hw)
  have hsingleton {w : Q 5 → 𝔽₃} (h₁ : (sites w).card = 1) :
      (sites (freeTwist w)).card = 5 := by
    obtain ⟨x, hx⟩ := card_eq_one.mp h₁
    exact freeTwist_support_card_of_singleton hx
  have hE (U : Finset (Q 4)) : (E U).card ≤ 8 := by
    rw [← parity_class_size (cubeParity p)]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have htotal (U : Finset (Q 4)) : (E U).card + (O U).card = U.card :=
    card_filter_add_card_filter_not (s := U) _
  have hO : (O S).card + (O T).card ≤ 8 := by
    have hdis : Disjoint (O S) (O T) := by
      refine disjoint_left.mpr (fun i hi hj => ?_)
      have him : i ∈ S ∩ T := mem_inter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hj).1⟩
      rw [show S ∩ T = {p, q} from hpq, mem_insert, mem_singleton] at him
      rcases him with rfl | rfl
      · exact (mem_filter.mp hi).2 rfl
      · exact (mem_filter.mp hi).2 hsame.symm
    rw [← card_union_of_disjoint hdis, ← parity_complement_size (cubeParity p)]
    exact card_le_card (union_subset (filter_subset_filter _ (subset_univ _))
      (filter_subset_filter _ (subset_univ _)))
  have hbound := small_weight (hE S) (hE T) hO
    ((htotal S).trans_le ((card_le_nine S hlineR).trans (by decide)))
    ((htotal T).trans_le ((card_le_nine T hlineB).trans (by decide)))
    hcap.1 hcap.2.1 hft hgt hcap.2.2.2.1 hcap.2.2.2.2
    (card_pos.mpr ⟨u, hu⟩) (card_pos.mpr ⟨v, hv⟩) hsingleton hsingleton
  rw [chosen_card_eq hr hσ hlineR (mem_inter.mp hp).1,
    chosen_card_eq hb hτ hlineB (mem_inter.mp hp).2] at hbig
  change 129 ≤ (E S).card * (sites f).card + (O S).card * (sites (freeTwist f)).card +
    ((E T).card * (sites g).card + (O T).card * (sites (freeTwist g)).card) at hbig
  change (E S).card * (sites f).card + (O S).card * (sites (freeTwist f)).card +
    ((E T).card * (sites g).card + (O T).card * (sites (freeTwist g)).card) ≤ 120 at hbound
  omega

#print axioms pure_circuit_of_two_mixed

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoMixedPureCircuit
