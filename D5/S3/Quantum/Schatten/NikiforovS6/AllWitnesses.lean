/- GID: D5/S3/Quantum/Schatten/NikiforovS6/AllWitnesses
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/AllWitnesses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The checked catalog covers all fifteen-bit normalized core codes. -/

import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B00
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B01
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B02
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B03
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B04
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B05
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B06
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B07
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B08
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B09
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B10
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B11
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B12
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B13
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B14
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B15
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B16
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B17
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B18
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B19
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B20
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B21
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B22
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B23
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B24
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B25
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B26
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B27
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B28
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B29
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B30
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B31
import D5.S3.Quantum.Schatten.NikiforovS6.Witnesses.B32

/-!
The normalized core masks cover all fifteen-bit codes. The integer separator
vectors and multipliers come from the exact certificates at
https://github.com/the-omega-institute/trureturing-experiments/tree/2f3ccc5a4c7b2d1808b1829b845bf6294fc13b56/docs/reports/nikiforov-s6 .
-/

namespace D5.S3.Quantum.Schatten.NikiforovS6

def catalog : List CatalogRow :=
  rowsB00 ++ rowsB01 ++ rowsB02 ++ rowsB03 ++
  rowsB04 ++ rowsB05 ++ rowsB06 ++ rowsB07 ++
  rowsB08 ++ rowsB09 ++ rowsB10 ++ rowsB11 ++
  rowsB12 ++ rowsB13 ++ rowsB14 ++ rowsB15 ++
  rowsB16 ++ rowsB17 ++ rowsB18 ++ rowsB19 ++
  rowsB20 ++ rowsB21 ++ rowsB22 ++ rowsB23 ++
  rowsB24 ++ rowsB25 ++ rowsB26 ++ rowsB27 ++
  rowsB28 ++ rowsB29 ++ rowsB30 ++ rowsB31 ++
  rowsB32

theorem catalog_checked : catalog.all CatalogRow.check = true := by
  simp only [catalog, List.all_append, Bool.true_and,
    rowsB00_checked, rowsB01_checked, rowsB02_checked, rowsB03_checked,
    rowsB04_checked, rowsB05_checked, rowsB06_checked, rowsB07_checked,
    rowsB08_checked, rowsB09_checked, rowsB10_checked, rowsB11_checked,
    rowsB12_checked, rowsB13_checked, rowsB14_checked, rowsB15_checked,
    rowsB16_checked, rowsB17_checked, rowsB18_checked, rowsB19_checked,
    rowsB20_checked, rowsB21_checked, rowsB22_checked, rowsB23_checked,
    rowsB24_checked, rowsB25_checked, rowsB26_checked, rowsB27_checked,
    rowsB28_checked, rowsB29_checked, rowsB30_checked, rowsB31_checked,
    rowsB32_checked]

/-- Each catalog row supplies a valid exclusion certificate. -/
theorem catalog_evidence : catalog.all (fun r => r.evidence.check r.code) = true := by
  simp only [catalog, List.all_append, Bool.true_and,
    rowsB00_evidence, rowsB01_evidence, rowsB02_evidence, rowsB03_evidence,
    rowsB04_evidence, rowsB05_evidence, rowsB06_evidence, rowsB07_evidence,
    rowsB08_evidence, rowsB09_evidence, rowsB10_evidence, rowsB11_evidence,
    rowsB12_evidence, rowsB13_evidence, rowsB14_evidence, rowsB15_evidence,
    rowsB16_evidence, rowsB17_evidence, rowsB18_evidence, rowsB19_evidence,
    rowsB20_evidence, rowsB21_evidence, rowsB22_evidence, rowsB23_evidence,
    rowsB24_evidence, rowsB25_evidence, rowsB26_evidence, rowsB27_evidence,
    rowsB28_evidence, rowsB29_evidence, rowsB30_evidence, rowsB31_evidence,
    rowsB32_evidence]

private theorem catalog_mask :
    codeMask (orbitCodes (catalog.map CatalogRow.code)) = (1 <<< 32768) - 1 := by
  simp only [catalog, List.map_append, orbit_codes_append, code_mask_append,
    rowsB00_mask, rowsB01_mask, rowsB02_mask, rowsB03_mask,
    rowsB04_mask, rowsB05_mask, rowsB06_mask, rowsB07_mask,
    rowsB08_mask, rowsB09_mask, rowsB10_mask, rowsB11_mask,
    rowsB12_mask, rowsB13_mask, rowsB14_mask, rowsB15_mask,
    rowsB16_mask, rowsB17_mask, rowsB18_mask, rowsB19_mask,
    rowsB20_mask, rowsB21_mask, rowsB22_mask, rowsB23_mask,
    rowsB24_mask, rowsB25_mask, rowsB26_mask, rowsB27_mask,
    rowsB28_mask, rowsB29_mask, rowsB30_mask, rowsB31_mask,
    rowsB32_mask]
  decide

theorem catalog_covers (c : ℕ) (hc : c < 32768) :
    (codeMask (orbitCodes (catalog.map CatalogRow.code))).testBit c = true := by
  rw [catalog_mask, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact hc

end D5.S3.Quantum.Schatten.NikiforovS6
