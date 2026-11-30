import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SixPureComplement

/-! Two-dimensional shortenings of the six-bank complement admit explicit
rows after changing from the false-prefix to the true-prefix Huang signs. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixComplementPlanes

open Finset
open BalancedCriticalSpectrum (Q)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten mem_shorten)
open Q9EightCircuitComplement (orbitBanks)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9SixPureComplement (complementField mem_six_complement_iff)
open Q9TransverseSelfDual (code)

local notation "𝔽₃" => ZMod 3

/-- The transverse change of sign from false prefixes to true prefixes. -/
def gauge (p : Q 4) : 𝔽₃ := if p 1 = p 3 then 1 else -1

/-- The eight-bank shortening consists of four edges along transverse axis zero. -/
def eightBanks : Finset (Q 4) :=
  ({0, 1, 6, 7, 10, 11, 12, 13} : Finset Mask).map cubeMask.toEmbedding

/-- A nine-bank plane with a single omitted bank in the six-bank complement. -/
def nineBanks : Finset (Q 4) :=
  ({0, 1, 6, 7, 10, 12, 13, 14, 15} : Finset Mask).map cubeMask.toEmbedding

/-- The four projective evaluations of the eight-bank plane in true-prefix signs. -/
def eightRow (x y : 𝔽₃) (p : Mask) : 𝔽₃ :=
  ![-x-y, -x-y, 0, 0, 0, 0, x-y, x-y, 0, 0, x, x, y, y, 0, 0] p

/-- The nine-bank plane has two isolated transverse edges and additional coupled rows. -/
def nineRow (x y : 𝔽₃) (p : Mask) : 𝔽₃ :=
  ![-x, -x, 0, 0, 0, 0, -x+y, -x, 0, 0, -y, 0, x+y, x, y, y] p

private theorem eight_sub : eightBanks ⊆ (orbitBanks 1 0)ᶜ := by decide +kernel
private theorem nine_sub : nineBanks ⊆ (orbitBanks 1 0)ᶜ := by decide +kernel

private theorem extend {f : Q 4 → 𝔽₃} {S : Finset (Q 4)}
    (hS : S ⊆ (orbitBanks 1 0)ᶜ) (hf : f ∈ shorten code S) :
    f = complementField (f (cubeMask 0)) (f (cubeMask 6)) (f (cubeMask 15)) := by
  obtain ⟨hc, hzero⟩ := mem_shorten.mp hf
  exact (mem_six_complement_iff f).mp (mem_shorten.mpr
    ⟨hc, fun p hp => hzero p fun h => hp (hS h)⟩)

private theorem eight_complete : ∀ (a b : 𝔽₃) (p : Mask),
    gauge (cubeMask p) * complementField a b 0 (cubeMask p) =
      eightRow (a + b) (a - b) p := by decide +kernel

private theorem nine_complete : ∀ (a z : 𝔽₃) (p : Mask),
    gauge (cubeMask p) * complementField a (-a - z) z (cubeMask p) =
      nineRow (-a) z p := by decide +kernel

private theorem value_at_eleven : ∀ a b z : 𝔽₃,
    complementField a b z (cubeMask 11) = a + b + z := by decide +kernel

/-- Each shortened word on the four-edge matching lies in the displayed
projective plane. The two parameters can be read from actual banks. -/
theorem eight_shortening_rows {f : Q 4 → 𝔽₃} (hf : f ∈ shorten code eightBanks) :
    ∀ p : Mask, gauge (cubeMask p) * f (cubeMask p) =
      eightRow (f (cubeMask 0) + f (cubeMask 6)) (f (cubeMask 0) - f (cubeMask 6)) p := by
  have hz := (mem_shorten.mp hf).2 (cubeMask 15) (by decide +kernel)
  have he := extend eight_sub hf
  rw [hz] at he
  intro p
  conv_lhs => rw [he]
  exact eight_complete _ _ _

/-- A single exterior zero row in the three-coordinate complement leaves the
nine-bank plane. -/
theorem nine_shortening_rows {f : Q 4 → 𝔽₃} (hf : f ∈ shorten code nineBanks) :
    ∀ p : Mask, gauge (cubeMask p) * f (cubeMask p) =
      nineRow (-(f (cubeMask 0))) (f (cubeMask 15)) p := by
  have hzero := (mem_shorten.mp hf).2 (cubeMask 11) (by decide +kernel)
  have he := extend nine_sub hf
  conv_lhs at hzero => rw [he, value_at_eleven]
  have hy : f (cubeMask 6) = -f (cubeMask 0) - f (cubeMask 15) := by
    linear_combination hzero
  rw [hy] at he
  intro p
  conv_lhs => rw [he]
  exact nine_complete _ _ _

#print axioms eight_shortening_rows
#print axioms nine_shortening_rows

end Q9SixComplementPlanes
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
