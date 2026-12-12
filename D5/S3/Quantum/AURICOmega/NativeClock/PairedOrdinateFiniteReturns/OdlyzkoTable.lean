/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns.observed_table_certified; instance=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable.batches; result=D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/OdlyzkoTable.certified_row_octant
   digest: Assemble the exact double-clock histogram and recover physical labels for enclosed zeros. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows0
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows1
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows2
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.OdlyzkoRows3

/-! Assemble the exact double-clock histogram and recover physical labels for enclosed zeros. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.Odlyzko

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationWindows
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.HardBins

set_option maxHeartbeats 2000000 in
private theorem chunk000_certified : chunk000.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk000_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk000 = chunk000Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk001_certified : chunk001.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk001_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk001 = chunk001Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk002_certified : chunk002.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk002_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk002 = chunk002Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk003_certified : chunk003.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk003_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk003 = chunk003Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk004_certified : chunk004.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk004_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk004 = chunk004Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk005_certified : chunk005.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk005_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk005 = chunk005Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk006_certified : chunk006.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk006_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk006 = chunk006Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk007_certified : chunk007.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk007_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk007 = chunk007Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk008_certified : chunk008.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk008_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk008 = chunk008Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk009_certified : chunk009.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk009_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk009 = chunk009Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk010_certified : chunk010.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk010_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk010 = chunk010Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk011_certified : chunk011.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk011_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk011 = chunk011Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk012_certified : chunk012.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk012_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk012 = chunk012Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk013_certified : chunk013.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk013_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk013 = chunk013Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk014_certified : chunk014.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk014_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk014 = chunk014Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk015_certified : chunk015.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk015_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk015 = chunk015Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk016_certified : chunk016.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk016_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk016 = chunk016Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk017_certified : chunk017.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk017_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk017 = chunk017Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk018_certified : chunk018.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk018_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk018 = chunk018Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk019_certified : chunk019.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk019_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk019 = chunk019Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk020_certified : chunk020.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk020_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk020 = chunk020Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk021_certified : chunk021.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk021_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk021 = chunk021Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk022_certified : chunk022.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk022_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk022 = chunk022Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk023_certified : chunk023.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk023_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk023 = chunk023Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk024_certified : chunk024.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk024_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk024 = chunk024Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk025_certified : chunk025.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk025_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk025 = chunk025Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk026_certified : chunk026.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk026_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk026 = chunk026Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk027_certified : chunk027.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk027_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk027 = chunk027Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk028_certified : chunk028.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk028_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk028 = chunk028Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk029_certified : chunk029.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk029_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk029 = chunk029Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk030_certified : chunk030.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk030_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk030 = chunk030Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk031_certified : chunk031.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk031_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk031 = chunk031Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk032_certified : chunk032.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk032_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk032 = chunk032Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk033_certified : chunk033.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk033_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk033 = chunk033Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk034_certified : chunk034.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk034_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk034 = chunk034Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk035_certified : chunk035.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk035_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk035 = chunk035Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk036_certified : chunk036.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk036_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk036 = chunk036Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk037_certified : chunk037.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk037_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk037 = chunk037Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk038_certified : chunk038.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk038_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk038 = chunk038Counts := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem chunk039_certified : chunk039.all
    (fun row => certifies false row.1 row.2.1 && certifies true row.1 row.2.2) = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem chunk039_histogram : D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.TabulationCounting.histogram chunk039 = chunk039Counts := by
  decide +kernel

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
