import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneAnchoredShell

/-! Shared origins that detect a shortened Huang code confine every column to
the same free shell, including shortenings of dimension greater than one. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9DetectingAnchoredShell

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten shortenedRestriction)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9CycleShellCapacity (Label shellCoeff freeRow)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression
  (exists_mod_three_transverse_eigenvector freeAction freeSignAction freeTwist
    freeTwist_involutive twistBanks)
open Q9TransverseEdgeProfile (bank)
open Q9TransverseSelfDual (code mem_code)

set_option linter.style.longLine false
open private column_fixed line_ratios raw_sites raw_sites_nonempty cross_dist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity
open private mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private bankMod freeSignAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private freeWord shell_prefix_sign rowSign rowSign_ne_zero code_exists freeRow_eq_action from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneAnchoredShell
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
set_option linter.style.longLine true

local notation "𝔽₃" => ZMod 3
local notation "origin" => (fun _ : Fin 5 => false)

open Classical in
/-- A line after restriction suffices for a common chosen free word, even
when the full shortening has pure directions invisible on the shared banks. -/
theorem exists_common_free_word {C : Finset (Q 9)} {b : Bool} {M : Finset (Q 4)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (hM : M.Nonempty) (hsub : M ⊆ chosenSupport C b)
    (hline : finrank 𝔽₃ (shortenedRestriction code (chosenSupport C b) M) = 1)
    (hpar : ∀ p ∈ M, cubeParity p = false) :
    ∃ u : Q 5, ∀ p ∈ M, lift u p ∈ bank C transverse b p := by
  obtain ⟨q, hq⟩ := hM
  obtain ⟨x, hx, hxz, hxe⟩ := exists_mod_three_transverse_eigenvector hr hb q (hsub hq)
  obtain ⟨σ, hσ⟩ := hb
  obtain ⟨u, hu⟩ := raw_sites_nonempty hσ (hsub hq)
  refine ⟨u, fun p hp => ?_⟩
  obtain ⟨y, hy, hyz, hye⟩ :=
    exists_mod_three_transverse_eigenvector hr ⟨σ, hσ⟩ p (hsub hp)
  obtain ⟨a, ha, hratio⟩ := line_ratios hq hp hline hx hy
    (mem_shorten.mpr ⟨(mem_code x).mpr hxe, hxz⟩)
    (mem_shorten.mpr ⟨(mem_code y).mpr hye, hyz⟩)
  obtain ⟨hz, he⟩ := column_fixed (b := b) hr hσ u
  have hh := hratio _ (mem_shorten.mpr ⟨(mem_code _).mpr he, hz⟩)
  have hraw : bankMod C σ b p u = a * bankMod C σ b q u := by
    simpa only [twistBanks, hpar p hp, hpar q hq, Bool.false_eq_true, ite_false] using hh
  apply (raw_sites hσ p u).mp
  apply mem_sites.mpr
  rw [hraw]
  exact mul_ne_zero ha (mem_sites.mp hu)

open Classical in
/-- If evaluation at the even mixed banks detects every word of the
shortening, common origins constrain the entire free field. The five ternary
digits at each bank form columns in the original shortened transverse code. -/
theorem exists_detected_shell_labels {C D : Finset (Q 9)} {M : Finset (Q 4)}
    (hr : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (hpar : ∀ p ∈ M, cubeParity p = false)
    (hanchor : ∀ p ∈ M, lift origin p ∈ bank C transverse false p)
    (hdetect : ∀ f ∈ shorten code (chosenSupport D false), (∀ p ∈ M, f p = 0) → f = 0) :
    ∃ σ : Q 9 → ℝ, IsSwitching D σ ∧ ∃ labels : Q 4 → Label,
      (∀ u : Fin 32, (fun p => (shellCoeff (labels p).val u.val : 𝔽₃)) ∈
        shorten code (chosenSupport D false)) ∧
      (∀ (p : Q 4) (u : Fin 32),
        (if cubeParity p then (freeRow (labels p).val u.val : 𝔽₃)
          else (shellCoeff (labels p).val u.val : 𝔽₃)) =
        (if cubeParity p then -rowSign (freeWord u) else rowSign (freeWord u)) *
          bankMod D σ false p (freeWord u)) := by
  obtain ⟨σ, hσ⟩ := hb
  let g := bankMod D σ false
  let F := twistBanks g
  have hcol (u : Q 5) : (fun p => F p u) ∈ shorten code (chosenSupport D false) := by
    obtain ⟨hz, he⟩ := column_fixed (b := false) hr hσ u
    exact mem_shorten.mpr ⟨(mem_code _).mpr he, hz⟩
  have hsupp (u : Q 5) (hu : hammingDist origin u ≠ 4) : (fun p => F p u) = 0 := by
    apply hdetect _ (hcol u)
    intro p hp
    by_contra hn
    have hraw : g p u ≠ 0 := by
      simpa only [F, twistBanks, hpar p hp, Bool.false_eq_true, ite_false] using hn
    exact hu (cross_dist hsep hmask (hanchor p hp)
      ((raw_sites hσ p u).mp (mem_sites.mpr hraw)))
  have hsign (p : Q 4) : freeSignAction (F p) = -(F p) := by
    funext u
    rw [freeSignAction_apply, Pi.neg_apply]
    by_cases hu : hammingDist origin u = 4
    · rw [shell_prefix_sign u hu, Int.cast_neg, Int.cast_one, neg_one_mul]
    · have hz : F p u = 0 := congrFun (hsupp u hu) p
      rw [hz, mul_zero, neg_zero]
  have htwist (p : Q 4) : freeTwist (F p) = -freeAction (F p) := by
    change freeAction (freeSignAction (F p)) = _
    rw [hsign, map_neg]
  have hcodes (p : Q 4) : ∃ label : Label, ∀ u : Fin 32,
      (shellCoeff label.val u.val : 𝔽₃) = rowSign (freeWord u) * F p (freeWord u) :=
    code_exists _ fun u hu => by
      have hz : F p (freeWord u) = 0 := congrFun (hsupp (freeWord u) hu) p
      rw [hz, mul_zero]
  choose labels hcoeff using hcodes
  refine ⟨σ, hσ, labels, fun u => ?_, fun p u => ?_⟩
  · have ht : (fun p => (shellCoeff (labels p).val u.val : 𝔽₃)) =
        rowSign (freeWord u) • (fun p => F p (freeWord u)) := by
      funext p
      exact hcoeff p u
    rw [ht]
    exact (shorten code (chosenSupport D false)).smul_mem _ (hcol (freeWord u))
  · rw [hcoeff, freeRow_eq_action _ _ (hcoeff p)]
    change _ = _ * g p (freeWord u)
    cases hp : cubeParity p
    · simp [F, twistBanks, hp]
    · have hrestore : freeTwist (F p) = g p := by
        simpa only [F, twistBanks, hp, ite_true] using freeTwist_involutive (g p)
      rw [← hrestore, htwist]
      simp

#print axioms exists_detected_shell_labels

end Q9DetectingAnchoredShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
