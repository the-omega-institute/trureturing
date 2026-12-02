/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThreeMixedCodeDuality
   generality: G
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two Huang shortenings have complementary restrictions to three mixed banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseSelfDual
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression

/-! Three mixed banks force complementary restrictions of dimensions one and
two in the signed transverse code for the five-free-axis branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedCodeDuality

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening
open Q9ChosenBankTransport (chosenSupport)
open Q9ModThreeTransverseCompression (exists_mod_three_transverse_eigenvector)
open Q9TransverseSelfDual (code mem_code pairing code_orthogonal pairing_eq_diagonal paritySign
  paritySign_ne_zero)
open Q9ModThreeRowCovariance (huangRow)
local notation "restrictCode" => D5.S3.LinearAlgebra.DiagonalCodeShortening.restrict

open Classical in
/-- Any chosen bank in an overlap detects a nonzero punctured codeword. -/
private theorem restriction_ne_bot {C : Finset (Q 9)} {b : Bool} {M : Finset (Q 4)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced C)
    {p : Q 4} (hp : p ∈ M) (hpc : p ∈ chosenSupport C b) :
    shortenedRestriction code (chosenSupport C b) M ≠ ⊥ := by
  obtain ⟨x, hxp, hxzero, hxrow⟩ := exists_mod_three_transverse_eigenvector hr hb p hpc
  have hx : x ∈ shorten code (chosenSupport C b) :=
    mem_shorten.mpr ⟨(mem_code x).mpr hxrow, hxzero⟩
  have hres : restrictCode M x ∈ shortenedRestriction code (chosenSupport C b) M :=
    ⟨x, hx, rfl⟩
  intro ht
  rw [ht, Submodule.mem_bot] at hres
  exact hxp (congrFun hres ⟨p, hp⟩)

open Classical in
/-- With thirteen pure and three mixed chosen banks, the two colour restrictions
to the mixed coordinates are orthogonal complements of dimensions one and two. -/
theorem mixed_restrictions {R B : Finset (Q 9)} (b : Bool)
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3)
    (hs : ((hypercube 9).induce (B : Set (Q 9))).IsRegularOfDegree 3)
    (hbR : IsBalanced R) (hbB : IsBalanced B)
    (hcover : chosenSupport R b ∪ chosenSupport B b = univ)
    (hthree : (chosenSupport R b ∩ chosenSupport B b).card = 3) :
    let M := chosenSupport R b ∩ chosenSupport B b
    let A := shortenedRestriction code (chosenSupport R b) M
    let D := shortenedRestriction code (chosenSupport B b) M
    D = (diagonalPairing (restrictCode M paritySign)).orthogonal A ∧
      ((finrank (ZMod 3) A = 1 ∧ finrank (ZMod 3) D = 2) ∨
       (finrank (ZMod 3) A = 2 ∧ finrank (ZMod 3) D = 1)) := by
  let A := chosenSupport R b
  let D := chosenSupport B b
  let M := A ∩ D
  have hMc : M.card = 3 := hthree
  have hM : M.Nonempty := card_pos.mp (hMc.symm ▸ (by decide : 0 < 3))
  obtain ⟨p, hp⟩ := hM
  have hpA : p ∈ A := (mem_inter.mp hp).1
  have hpD : p ∈ D := (mem_inter.mp hp).2
  have hcode : code = (diagonalPairing paritySign).orthogonal code := by
    rw [← pairing_eq_diagonal, code_orthogonal]
  exact ⟨overlap_eq_orthogonal paritySign paritySign_ne_zero code hcode A D hcover,
    overlap_line_plane paritySign paritySign_ne_zero code hcode A D hcover hthree
      (restriction_ne_bot hr hbR hp hpA) (restriction_ne_bot hs hbB hp hpD)⟩

open Classical in
/-- Every occupied coordinate detects the shortened line. Its generator therefore has
full support on the three shared coordinates and gives a relation with three nonzero
coefficients on the other colour. -/
theorem nonzero_row_of_mixed_line {R B : Finset (Q 9)} {b : Bool} {p q r : Q 4}
    (hr : ((hypercube 9).induce (R : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced R)
    (hcover : chosenSupport R b ∪ chosenSupport B b = univ)
    (hM : chosenSupport R b ∩ chosenSupport B b = {p, q, r})
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hline : finrank (ZMod 3) (shortenedRestriction code (chosenSupport R b)
      (chosenSupport R b ∩ chosenSupport B b)) = 1) :
    ∃ a d e : ZMod 3, a ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧
      ∀ y : Q 4 → ZMod 3, (∀ s ∉ chosenSupport B b, y s = 0) →
        (∀ s, huangRow y s = y s) → a * y p + d * y q + e * y r = 0 := by
  let M := chosenSupport R b ∩ chosenSupport B b
  let A := shortenedRestriction code (chosenSupport R b) M
  have hMp : p ∈ M := by simp [M, hM]
  obtain ⟨x, hxp, hxzero, hxrow⟩ :=
    exists_mod_three_transverse_eigenvector hr hb p (mem_inter.mp hMp).1
  have hxA : restrictCode M x ∈ A := ⟨x, mem_shorten.mpr ⟨(mem_code x).mpr hxrow, hxzero⟩, rfl⟩
  let z : A := ⟨restrictCode M x, hxA⟩
  have hz : z ≠ 0 := by
    intro he
    exact hxp (congrArg (fun v : A => v.val ⟨p, hMp⟩) he)
  have hx (s : Q 4) (hs : s ∈ M) : x s ≠ 0 := by
    obtain ⟨v, hvs, hvzero, hvrow⟩ :=
      exists_mod_three_transverse_eigenvector hr hb s (mem_inter.mp hs).1
    have hvA : restrictCode M v ∈ A :=
      ⟨v, mem_shorten.mpr ⟨(mem_code v).mpr hvrow, hvzero⟩, rfl⟩
    obtain ⟨k, he⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hline
      (⟨restrictCode M v, hvA⟩ : A)
    have hval : k * x s = v s := congrArg (fun t : A => t.val ⟨s, hs⟩) he
    intro hsx
    exact hvs (by simpa [hsx] using hval.symm)
  have hMq : q ∈ M := by simp [M, hM]
  have hMr : r ∈ M := by simp [M, hM]
  refine ⟨paritySign p * x p, paritySign q * x q, paritySign r * x r,
    mul_ne_zero (paritySign_ne_zero _) (hx _ hMp),
    mul_ne_zero (paritySign_ne_zero _) (hx _ hMq),
    mul_ne_zero (paritySign_ne_zero _) (hx _ hMr), ?_⟩
  intro y hyzero hyrow
  have hcode : code = (diagonalPairing paritySign).orthogonal code := by
    rw [← pairing_eq_diagonal, code_orthogonal]
  have hy : restrictCode M y ∈ shortenedRestriction code (chosenSupport B b) M :=
    ⟨y, mem_shorten.mpr ⟨(mem_code y).mpr hyrow, hyzero⟩, rfl⟩
  rw [overlap_eq_orthogonal paritySign paritySign_ne_zero code hcode _ _ hcover] at hy
  have hs := LinearMap.BilinForm.mem_orthogonal_iff.mp hy _ hxA
  simp only [diagonalPairing_apply, restrict_apply] at hs
  have hsum : ∑ s ∈ M, paritySign s * x s * y s = 0 :=
    (Finset.sum_coe_sort M (fun s => paritySign s * x s * y s)).symm.trans hs
  simpa [M, hM, sum_insert, hpq, hpr, hqr, add_assoc] using hsum

#print axioms mixed_restrictions

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedCodeDuality
