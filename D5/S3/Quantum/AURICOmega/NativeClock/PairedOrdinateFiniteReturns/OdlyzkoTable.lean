/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Assemble the exact double-clock histogram and recover physical labels for enclosed zeros. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows0
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows1
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows2
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows3

/-! Assemble the exact double-clock histogram and recover physical labels for enclosed zeros. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.Odlyzko

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationWindows D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins

/-- Exact decimals and certified floors from the first ten thousand records,
in their source order. -/
def batches : List (Array Row) := [
  chunk000, chunk001, chunk002, chunk003, chunk004,
  chunk005, chunk006, chunk007, chunk008, chunk009,
  chunk010, chunk011, chunk012, chunk013, chunk014,
  chunk015, chunk016, chunk017, chunk018, chunk019,
  chunk020, chunk021, chunk022, chunk023, chunk024,
  chunk025, chunk026, chunk027, chunk028, chunk029,
  chunk030, chunk031, chunk032, chunk033, chunk034,
  chunk035, chunk036, chunk037, chunk038, chunk039
]

private theorem all_certified :
    batches.all (fun rows => rows.all
      (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2)) = true := by
  simp only [batches, List.all_cons, List.all_nil, chunk000_certified, chunk001_certified, chunk002_certified, chunk003_certified, chunk004_certified,
    chunk005_certified, chunk006_certified, chunk007_certified, chunk008_certified, chunk009_certified,
    chunk010_certified, chunk011_certified, chunk012_certified, chunk013_certified, chunk014_certified,
    chunk015_certified, chunk016_certified, chunk017_certified, chunk018_certified, chunk019_certified,
    chunk020_certified, chunk021_certified, chunk022_certified, chunk023_certified, chunk024_certified,
    chunk025_certified, chunk026_certified, chunk027_certified, chunk028_certified, chunk029_certified,
    chunk030_certified, chunk031_certified, chunk032_certified, chunk033_certified, chunk034_certified,
    chunk035_certified, chunk036_certified, chunk037_certified, chunk038_certified, chunk039_certified, Bool.and_self]

theorem table_row_certified (rows : Array Row) (hrows : rows ∈ batches)
    (i : ℕ) (hi : i < rows.size) :
    (certifies false rows[i].1 rows[i].2.1 && certifies true rows[i].1 rows[i].2.2) = true := by
  have h := List.all_eq_true.mp all_certified rows hrows
  exact Array.all_eq_true.mp h i hi

/-- Any ordinate from a certified row has this clock's label, including
throughout the entire three-unit enclosure. The returned label is strictly
interior, so its negative-ordinate label is given by common reversal. -/
theorem certified_row_octant (third : Bool) (row : Row) (γ : ℝ)
    (h : (certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true)
    (low : ((row.1-3 : ℤ) : ℝ) / (ordinateScale : ℝ) ≤ γ)
    (high : γ ≤ ((row.1+3 : ℤ) : ℝ) / (ordinateScale : ℝ)) :
    let x := γ * Real.log (if third then 3 else 2) / (2*Real.pi)
    let floor := if third then row.2.2 else row.2.1
    (bin x).val = (floor % 8).toNat ∧ bin (-x) = (bin x).rev := by
  dsimp only
  let k := if third then row.2.2 else row.2.1
  have cert : certifies third row.1 k = true := by
    cases third
    · simpa only [k, Bool.false_eq_true, ↓reduceIte] using (Bool.and_eq_true_iff.mp h).1
    · simpa only [k, ↓reduceIte] using (Bool.and_eq_true_iff.mp h).2
  obtain ⟨lower,upper⟩ := certified_floor third row.1 k γ cert low high
  let x := γ * Real.log (if third then 3 else 2) / (2*Real.pi)
  have equate : 8*x = γ*clockRate third := by
    unfold x clockRate
    ring
  obtain ⟨code_value, interior⟩ := fractional_bin_from_floor x k
    (equate ▸ lower) (equate ▸ upper)
  exact ⟨congrArg Int.toNat code_value, bin_reverse x interior⟩

/-- The 64 weights include both physical signs for each of the exact table
addresses and are aggregated from the certified batches. -/
def signedCount (label : Fin 64) : ℕ :=
  ((batches.map histogram).map fun weights => weights[label.val]!).sum

def verifiedCounts : Array ℕ := #[161, 264, 270, 268, 290, 283, 255, 153, 242, 331, 374, 379, 362, 361, 331, 247, 260, 354, 364, 392, 372, 364, 353, 251, 260, 360, 361, 373, 375, 385, 350, 255, 255, 350, 385, 375, 373, 361, 360, 260, 251, 353, 364, 372, 392, 364, 354, 260, 247, 331, 361, 362, 379, 374, 331, 242, 153, 255, 283, 290, 268, 270, 264, 161]

theorem signed_count_replay (label : Fin 64) :
    signedCount label = verifiedCounts[label.val]! := by
  unfold signedCount batches
  simp only [List.map_cons, List.map_nil, chunk000_histogram, chunk001_histogram, chunk002_histogram, chunk003_histogram, chunk004_histogram,
    chunk005_histogram, chunk006_histogram, chunk007_histogram, chunk008_histogram, chunk009_histogram,
    chunk010_histogram, chunk011_histogram, chunk012_histogram, chunk013_histogram, chunk014_histogram,
    chunk015_histogram, chunk016_histogram, chunk017_histogram, chunk018_histogram, chunk019_histogram,
    chunk020_histogram, chunk021_histogram, chunk022_histogram, chunk023_histogram, chunk024_histogram,
    chunk025_histogram, chunk026_histogram, chunk027_histogram, chunk028_histogram, chunk029_histogram,
    chunk030_histogram, chunk031_histogram, chunk032_histogram, chunk033_histogram, chunk034_histogram,
    chunk035_histogram, chunk036_histogram, chunk037_histogram, chunk038_histogram, chunk039_histogram]
  revert label
  decide +kernel

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.Odlyzko
