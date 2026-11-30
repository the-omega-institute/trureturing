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

#print axioms mixed_restrictions

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThreeMixedCodeDuality
