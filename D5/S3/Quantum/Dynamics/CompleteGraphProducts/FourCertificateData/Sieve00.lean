/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve00
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-checked-bezout-certificates)
   anchors: []
   utility: none
   digest: Checked sieve entries indexed by a multiple of the witness prime. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificateIndex

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate

private noncomputable def triple_2_2_2_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 2] 5 4 4 [
    "jTTb"]

def triple_2_2_2_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 2 d 5
    (checked_triple 2 2 2 5 triple_2_2_2_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 5 18 18 [
    "kBBLjjiSJgcTiBYkAJ"]

def triple_2_2_3_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 5
    (checked_triple 2 2 3 5 triple_2_2_3_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 7 18 18 [
    "eEDmTJZxaVpsxjGjZL"]

def triple_2_2_3_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 7
    (checked_triple 2 2 3 7 triple_2_2_3_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 11 18 18 [
    "IBlMio1EwRIlilxkUdVkpiqa"]

def triple_2_2_3_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 11
    (checked_triple 2 2 3 11 triple_2_2_3_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 13 18 18 [
    "mcYw4UaOBynWTZRw2mJW4eAJ"]

def triple_2_2_3_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 13
    (checked_triple 2 2 3 13 triple_2_2_3_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 17 17 17 [
    "i0ZALhSxdYugZFUPAD8UAhpsEFiiA"]

def triple_2_2_3_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 17
    (checked_triple 2 2 3 17 triple_2_2_3_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 19 18 18 [
    "sSUKDiHRFjvCr1eKpCpOLZ8UGK44tC"]

def triple_2_2_3_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 19
    (checked_triple 2 2 3 19 triple_2_2_3_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 23 18 18 [
    "2jisEFmsah0QaciFZKJfB1D6EQLLQa"]

def triple_2_2_3_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 23
    (checked_triple 2 2 3 23 triple_2_2_3_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 29 18 18 [
    "Hqodnz8qqFkorMCiDgIJV7xFIQdEVP"]

def triple_2_2_3_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 29
    (checked_triple 2 2 3 29 triple_2_2_3_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 31 18 18 [
    "UKGv8IJcXCR+Wp7um3jElHhd2QgIkg"]

def triple_2_2_3_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 31
    (checked_triple 2 2 3 31 triple_2_2_3_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 37 18 18 [
    "SiLKhcieARITWhPeDZDMNGUMXiGbUeWGNSbD"]

def triple_2_2_3_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 37
    (checked_triple 2 2 3 37 triple_2_2_3_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 41 18 18 [
    "GMHifFPklVnoOOimPMSikhTLfDYQJDEZCDbm"]

def triple_2_2_3_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 41
    (checked_triple 2 2 3 41 triple_2_2_3_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 43 18 18 [
    "mZJVchNoQOmaSOmghlVdWNhllUGbgGRClHYX"]

def triple_2_2_3_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 43
    (checked_triple 2 2 3 43 triple_2_2_3_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 47 18 18 [
    "kYesTBeanXDYNaEenMttHiWrFDQYutlSVeCs"]

def triple_2_2_3_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 47
    (checked_triple 2 2 3 47 triple_2_2_3_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 53 18 18 [
    "sSmRslKSuKeXXRVwtpliilcPkyIEtYoXh0CD"]

def triple_2_2_3_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 53
    (checked_triple 2 2 3 53 triple_2_2_3_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 59 18 18 [
    "UuY6CJBOBkbswmtrZyn0VrmWcqBFxhAtiGmR"]

def triple_2_2_3_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 59
    (checked_triple 2 2 3 59 triple_2_2_3_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 61 18 18 [
    "Z3RdQIwmykihiS8NeFXYoYHIPvtoqcICsgXO"]

def triple_2_2_3_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 61
    (checked_triple 2 2 3 61 triple_2_2_3_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 67 18 18 [
    "CQI7UPBEoIzUrChEBxHwB8G5rCCaomFimnL3shwwMI"]

def triple_2_2_3_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 67
    (checked_triple 2 2 3 67 triple_2_2_3_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 71 18 18 [
    "xGxSxNOk04iVHTRI+aQkXSEAi4gZ0CG8TiVXkoDWMD"]

def triple_2_2_3_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 71
    (checked_triple 2 2 3 71 triple_2_2_3_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 73 18 18 [
    "PqxyTuFE+liXHIPYAywvQOOcsRhZ1+5I0hWRsYD4JF"]

def triple_2_2_3_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 73
    (checked_triple 2 2 3 73 triple_2_2_3_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 79 18 18 [
    "KzNkZxT9yUhjum3q4yWEMVS8zJzjyMI0mMLdS5y4tk"]

def triple_2_2_3_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 79
    (checked_triple 2 2 3 79 triple_2_2_3_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 83 18 18 [
    "EtdRENfJcybFzkuSFE2Fd9CRS0tnJxN4FSE/O6wzjN"]

def triple_2_2_3_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 83
    (checked_triple 2 2 3 83 triple_2_2_3_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 89 18 18 [
    "xaIIFQEdGZK2QGEqZCCuYILdBYBdGfC5IpLjmFI0SF"]

def triple_2_2_3_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 89
    (checked_triple 2 2 3 89 triple_2_2_3_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_97Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 97 18 18 [
    "tIkl7rpZCUkHKsRvI8x2ZPiuFhHICKpqIOdKitCjMe"]

def triple_2_2_3_97 (d : ℕ) (hd : 97 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 97
    (checked_triple 2 2 3 97 triple_2_2_3_97Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_101Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 101 18 18 [
    "jEPCFmF8AG5JPpGfltAgu/YobWALbGDknUVyqOIJAB"]

def triple_2_2_3_101 (d : ℕ) (hd : 101 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 101
    (checked_triple 2 2 3 101 triple_2_2_3_101Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_103Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 103 18 18 [
    "r6pEFsEZFQeDlFtY472BIjCqtY5YEIgNSRqN+J5Bmx"]

def triple_2_2_3_103 (d : ℕ) (hd : 103 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 103
    (checked_triple 2 2 3 103 triple_2_2_3_103Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_107Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 107 18 18 [
    "sAN2zRqFbZJNwMbzoUkgXnseIdvEa5WOSSWnVZ5QtH"]

def triple_2_2_3_107 (d : ℕ) (hd : 107 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 107
    (checked_triple 2 2 3 107 triple_2_2_3_107Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_109Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 109 18 18 [
    "l1NmXydVI3gCQyZhN7kxMh+C0SwDbxiZyRXfh5oTpK"]

def triple_2_2_3_109 (d : ℕ) (hd : 109 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 109
    (checked_triple 2 2 3 109 triple_2_2_3_109Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_113Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 113 18 18 [
    "o30Qm4NuJhyM8Ca+9DyQdlKgVXFmIPOaySBQzIpCRV"]

def triple_2_2_3_113 (d : ℕ) (hd : 113 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 113
    (checked_triple 2 2 3 113 triple_2_2_3_113Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_127Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 127 18 18 [
    "kve+lTPBxL35NBPV09HhHtDJbnjfxH3no9k4ClSvfO"]

def triple_2_2_3_127 (d : ℕ) (hd : 127 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 127
    (checked_triple 2 2 3 127 triple_2_2_3_127Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_3_131Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 3] 131 18 18 [
    "P8lLONxISlVPAIkacFHQ8VVCI1QI6ATZvMSYxRiQQFjWc0EY"]

def triple_2_2_3_131 (d : ℕ) (hd : 131 ∣ d) : Entry 2 2 :=
  sieveEntry 3 d 131
    (checked_triple 2 2 3 131 triple_2_2_3_131Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 7 24 24 [
    "cTZLYeqMFG1hWyhMshLpsMU1"]

def triple_2_2_4_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 7
    (checked_triple 2 2 4 7 triple_2_2_4_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 17 24 24 [
    "nATMgrQjQIkwipIC360Yn2ItAKWBACmiSgKHkaFc"]

def triple_2_2_4_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 17
    (checked_triple 2 2 4 17 triple_2_2_4_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 19 24 24 [
    "RhJEfFYUdQRmcdAL1gAZpl7BRNxoZkt1AtCGFR+g"]

def triple_2_2_4_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 19
    (checked_triple 2 2 4 19 triple_2_2_4_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 23 24 24 [
    "mTTaGIbjRcW2xaqviD2cAZkWNI6EVgxUaBhLEa6Q"]

def triple_2_2_4_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 23
    (checked_triple 2 2 4 23 triple_2_2_4_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 29 24 24 [
    "QXCra29MtFX1bYCJKeMEYhlyQVCCUswLyVfN1tWd"]

def triple_2_2_4_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 29
    (checked_triple 2 2 4 29 triple_2_2_4_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 31 24 24 [
    "lnQPOh7OfuIyqIxZYlMVMxl6LzBT7xUieP0On0Pa"]

def triple_2_2_4_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 31
    (checked_triple 2 2 4 31 triple_2_2_4_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 37 24 24 [
    "HZDXghkKjcEaHCKVILNbaNWZKLZTdbdPjEaRCNkILTeSMGND"]

def triple_2_2_4_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 37
    (checked_triple 2 2 4 37 triple_2_2_4_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 41 24 24 [
    "iIZYCWeiRTcRbdbPPEVSDLYedJXbUDaDBKdFJYYHbMLDecjN"]

def triple_2_2_4_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 41
    (checked_triple 2 2 4 41 triple_2_2_4_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 43 24 24 [
    "RCAofZeqqTCNmqCWSnLdbBfKTjAMXVJCUnjankRpXMFGEgDT"]

def triple_2_2_4_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 43
    (checked_triple 2 2 4 43 triple_2_2_4_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 47 24 24 [
    "LAFsdPVduooLZWAXIRmqHfSeEAbMcilCddEipckbSbqsKETQ"]

def triple_2_2_4_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 47
    (checked_triple 2 2 4 47 triple_2_2_4_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 53 24 24 [
    "uodAYIwxVgkZxKEfRbYRGMObd0rAmUKWcMpFvVoRLkYdZyXh"]

def triple_2_2_4_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 53
    (checked_triple 2 2 4 53 triple_2_2_4_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 59 24 24 [
    "qWs5ieGPseIoY4eOSpzThLkkKeBIyckrsAMFvhWrZWLTkMyy"]

def triple_2_2_4_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 59
    (checked_triple 2 2 4 59 triple_2_2_4_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 61 24 24 [
    "1lFtId4rs27QjteMtKJ0rkiIhjpDApAU2PuUQSHqml0yj0W7"]

def triple_2_2_4_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 61
    (checked_triple 2 2 4 61 triple_2_2_4_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 67 24 24 [
    "vEuIgrKwY5ZzIeB6UAmNBsS151GEOIc5nHbgM8S0pB6oJDFNOuUtqgig"]

def triple_2_2_4_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 67
    (checked_triple 2 2 4 67 triple_2_2_4_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 71 24 24 [
    "5CYhxuWP0QZyKc8qtDRJdL2YQnsN5Ga7SoOBDc5TjeFFUEWJA/AIqylF"]

def triple_2_2_4_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 71
    (checked_triple 2 2 4 71 triple_2_2_4_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 73 24 24 [
    "bqQoRCSCWM5Bja0AIskmDmIUD4lUn8lriAgxw9Djoh1yEKlwizAWIXME"]

def triple_2_2_4_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 73
    (checked_triple 2 2 4 73 triple_2_2_4_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 79 24 24 [
    "kWA84tMNuoh1gcHdWB2GSHS1QDJVPGxD0HHIWWbVKXmMVjgzSbogLkxO"]

def triple_2_2_4_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 79
    (checked_triple 2 2 4 79 triple_2_2_4_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 83 24 24 [
    "Dv5IarSUeYyFCloIBxyLFlM9agmMB7sBhsXeMFKjCSEYBcQmJS2lgyIc"]

def triple_2_2_4_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 83
    (checked_triple 2 2 4 83 triple_2_2_4_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 89 24 24 [
    "mAN5KofIgwUmKSrIqpBtERSFNkmMbk1ABzgGhNqVGHYnKImCDFrKwhJI"]

def triple_2_2_4_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 89
    (checked_triple 2 2 4 89 triple_2_2_4_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_97Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 97 24 24 [
    "jStVTjmV7p1yVNsuyy0pCfQtr4pO38gRrgGI9BGr0YF0gDhIICMq7wvI"]

def triple_2_2_4_97 (d : ℕ) (hd : 97 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 97
    (checked_triple 2 2 4 97 triple_2_2_4_97Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_101Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 101 24 24 [
    "PLWozPYTIH4zKqDv511Pe2eOIFmMZ3E1qpSFMZDBroamkRjijrKt8x3J"]

def triple_2_2_4_101 (d : ℕ) (hd : 101 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 101
    (checked_triple 2 2 4 101 triple_2_2_4_101Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_103Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 103 24 24 [
    "beebKzrPsR4lHeS9o6qMAXgJLnWYjBnFKgcdkBUTkZJNTwLMUeBc6Xnt"]

def triple_2_2_4_103 (d : ℕ) (hd : 103 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 103
    (checked_triple 2 2 4 103 triple_2_2_4_103Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_107Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 107 24 24 [
    "xKm0BQRSAGKm0Siamp4WUj5+ziSdTa1Z2UIAjaItWSm1Yh7sYKbtA2oT"]

def triple_2_2_4_107 (d : ℕ) (hd : 107 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 107
    (checked_triple 2 2 4 107 triple_2_2_4_107Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_109Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 109 24 24 [
    "JzgWRpAyiRrEzxSipUGzEGIKy41MkSQpY6CmacoUlZCsSQXxwmP6qEvK"]

def triple_2_2_4_109 (d : ℕ) (hd : 109 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 109
    (checked_triple 2 2 4 109 triple_2_2_4_109Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_113Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 113 24 24 [
    "TJ11hDv6y8pLosltQeYTm1gxSANDIkCNHwWKFPCTCyH/5TpGTccZGH5b"]

def triple_2_2_4_113 (d : ℕ) (hd : 113 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 113
    (checked_triple 2 2 4 113 triple_2_2_4_113Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_127Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 127 24 24 [
    "vlVqNxsYJHqiy2LpZSWm0qobjiG3BtpGprnIuJ89FjXa68hFl79JTfOS"]

def triple_2_2_4_127 (d : ℕ) (hd : 127 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 127
    (checked_triple 2 2 4 127 triple_2_2_4_127Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_131Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 131 24 24 [
    "kImMSwEUvkiSxwHPl5Hg08SR48FWrQEH3FgP7wkSFk2O9hxVGsFCnc0ODARbWIHf"]

def triple_2_2_4_131 (d : ℕ) (hd : 131 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 131
    (checked_triple 2 2 4 131 triple_2_2_4_131Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_137Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 137 24 24 [
    "0xFGmMxhWNgUvEnJ6FgEqUBTHIIBCGFRVtSK6hwMsNiK5xxcThxaWJmUXVDik4Ae"]

def triple_2_2_4_137 (d : ℕ) (hd : 137 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 137
    (checked_triple 2 2 4 137 triple_2_2_4_137Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_139Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 139 24 24 [
    "NVkd3xFD/A3fUsTYFoDb+UBRQIICfFxDuJAVQNRXuRUaFF4P3pWIBR3bjYQiLQ2H"]

def triple_2_2_4_139 (d : ℕ) (hd : 139 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 139
    (checked_triple 2 2 4 139 triple_2_2_4_139Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_149Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 149 24 24 [
    "IKUiJZnDzp0k6gWb8R1ixRjZ01zkzNBJ1ICMGsxfjM0d1UWMB9iHSG2cN8xSTtGj"]

def triple_2_2_4_149 (d : ℕ) (hd : 149 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 149
    (checked_triple 2 2 4 149 triple_2_2_4_149Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_151Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 151 24 24 [
    "SwmdUZEfk04JysFgeZZloY1kXkhbDeYVQVBh1VWgLSRZG2nAkYFHut1kc8AMFQAX"]

def triple_2_2_4_151 (d : ℕ) (hd : 151 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 151
    (checked_triple 2 2 4 151 triple_2_2_4_151Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_157Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 157 24 24 [
    "XxRC+NBmbinX3dABFs0BzFjFd4nkrMxe81Se89SQBioKcoBCth1UUy2eMVnKrF3V"]

def triple_2_2_4_157 (d : ℕ) (hd : 157 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 157
    (checked_triple 2 2 4 157 triple_2_2_4_157Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_163Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 163 24 24 [
    "XOxIEYFU9dRODsXgYy4PiCklPyTifcSbxc1FT6RXMQlZWJXnuViUbUwCJWDWh8xX"]

def triple_2_2_4_163 (d : ℕ) (hd : 163 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 163
    (checked_triple 2 2 4 163 triple_2_2_4_163Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_167Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 167 24 24 [
    "uFJgc1QFpBggEEFpj65emVRRSV6nThio+gFnFmABGticXACni9WF5E3VJliAV05K"]

def triple_2_2_4_167 (d : ℕ) (hd : 167 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 167
    (checked_triple 2 2 4 167 triple_2_2_4_167Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_173Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 173 24 24 [
    "KO0ND1UQBm1EBK1NQG6ZvwlGMMZiFV1NN6kfOVApB2WZKxRP21YG1chNUaZCaYBd"]

def triple_2_2_4_173 (d : ℕ) (hd : 173 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 173
    (checked_triple 2 2 4 173 triple_2_2_4_173Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_179Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 179 24 24 [
    "2tjdMZydYWpODUDDhg1SjxGkB4Jfp+mLCpXQ2wFBtyEaC6wg4FmTfKzM1dJlcFhT"]

def triple_2_2_4_179 (d : ℕ) (hd : 179 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 179
    (checked_triple 2 2 4 179 triple_2_2_4_179Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_181Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 181 24 24 [
    "3JjPu+1Nld1WwITg5RzeVGQJiYEtnAHREJqccEzeIFYVsooSYCpIe45WupFi+lJp"]

def triple_2_2_4_181 (d : ℕ) (hd : 181 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 181
    (checked_triple 2 2 4 181 triple_2_2_4_181Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_191Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 191 24 24 [
    "1FzS+aZnJgbP76hvMO4OzNIEKoBPPMBFqprUE40guY0Wil1XD+YvHKzjy4Fsssiu"]

def triple_2_2_4_191 (d : ℕ) (hd : 191 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 191
    (checked_triple 2 2 4 191 triple_2_2_4_191Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_193Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 193 24 24 [
    "nu7Q8tqRtS3si6Tl6lor3SWBXBzG7AIIphhdTBsgFMyL7FAoUyplm4jbb2riCGau"]

def triple_2_2_4_193 (d : ℕ) (hd : 193 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 193
    (checked_triple 2 2 4 193 triple_2_2_4_193Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_197Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 197 24 24 [
    "PwQJbyWPVWkdo+wEqspnSYTQC7Vjn9nlKWZMoOmZs4iVEpKXH+1HKgBbD6gD6RXP"]

def triple_2_2_4_197 (d : ℕ) (hd : 197 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 197
    (checked_triple 2 2 4 197 triple_2_2_4_197Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_199Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 199 24 24 [
    "TOLZAyYOkEDfqAqXoMXeleXS3ARXfOUYKAVxV5yM1wHPB37X4qFTp5beDYkfKESf"]

def triple_2_2_4_199 (d : ℕ) (hd : 199 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 199
    (checked_triple 2 2 4 199 triple_2_2_4_199Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_211Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 211 24 24 [
    "zSpaze0z2y7fZJhjYCUXNNREGdcFmx6YBmS0AeTOyNWBK1QHd4ha91sSDqbmQhKH"]

def triple_2_2_4_211 (d : ℕ) (hd : 211 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 211
    (checked_triple 2 2 4 211 triple_2_2_4_211Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_223Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 223 24 24 [
    "PKrCxUn3wVgqFsgAIct2xQoiZrIybuyYiR7tbsEu1yqEvQgn7KBkYSHPE5SrR0yH"]

def triple_2_2_4_223 (d : ℕ) (hd : 223 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 223
    (checked_triple 2 2 4 223 triple_2_2_4_223Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_227Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 227 24 24 [
    "IUmrYg6UvBuDNRLJQPR3memKKkQg5S4NELD1DyMre/QmQzIaW5BnP9qzQ2ni8J8K"]

def triple_2_2_4_227 (d : ℕ) (hd : 227 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 227
    (checked_triple 2 2 4 227 triple_2_2_4_227Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_229Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 229 24 24 [
    "TX7SA/LwmqyXY2RNJurF+582Xxll62cgJBsnUC+b1eiUsSGUM53lrNXMQWbTEZQG"]

def triple_2_2_4_229 (d : ℕ) (hd : 229 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 229
    (checked_triple 2 2 4 229 triple_2_2_4_229Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_233Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 233 24 24 [
    "29bvpwkqc5YiiMuaOhWaJbylbJ9wg2gVkjKsFx5upAbN514Xn60X0MUshpsfBfzX"]

def triple_2_2_4_233 (d : ℕ) (hd : 233 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 233
    (checked_triple 2 2 4 233 triple_2_2_4_233Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_239Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 239 24 24 [
    "IvVTnK4qmJxteV9GLSX6S7HbXAVmjkLMdKnqxI3kBsHoiZCbIsw6VoeogeejzU44"]

def triple_2_2_4_239 (d : ℕ) (hd : 239 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 239
    (checked_triple 2 2 4 239 triple_2_2_4_239Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_241Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 241 24 24 [
    "ZYcoXm+jDDDUMrTpyiAYePaM+Z4XFgq4Oy6T31qUWkwnFyRz4m1WSHt5DeRn7cMQ"]

def triple_2_2_4_241 (d : ℕ) (hd : 241 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 241
    (checked_triple 2 2 4 241 triple_2_2_4_241Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_251Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 251 24 24 [
    "Ly0IxI3DFHlCPigQTbYANQNCYUuLGUkeGb8b3MviMFRL/wbinfIea7cfKRic8t6X"]

def triple_2_2_4_251 (d : ℕ) (hd : 251 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 251
    (checked_triple 2 2 4 251 triple_2_2_4_251Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_257Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 257 24 24 [
    "mzcHIXrpGMzfhgZwATYYSGzakbMV7AtrFQbfthNl7DCLT4SbBKS+gWa4B9wb9aO/oHFoGNTQ"]

def triple_2_2_4_257 (d : ℕ) (hd : 257 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 257
    (checked_triple 2 2 4 257 triple_2_2_4_257Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_263Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 263 24 24 [
    "VbBTye6DKMgE2pEQpAMSXoAOZDYvwWUoKPZFJbbJjI8TUZyYBLJyaQ/rNDhC/6EI4DCEWu4G"]

def triple_2_2_4_263 (d : ℕ) (hd : 263 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 263
    (checked_triple 2 2 4 263 triple_2_2_4_263Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_269Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 269 24 24 [
    "qCA2xgmRcgqIHxMHRWMbGOjf8ic8IbaRFsyeACAChDBkVpjgzhDqzIFAVhJVXBLcIawhPiLJ"]

def triple_2_2_4_269 (d : ℕ) (hd : 269 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 269
    (checked_triple 2 2 4 269 triple_2_2_4_269Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_271Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 271 24 24 [
    "vDLBhFgLVEoCPwZ46PVqH/JR8qK+BHgSDWKBByXL4LtAHKkfLRVMaNaJE44gCoGGAHnLQiJZ"]

def triple_2_2_4_271 (d : ℕ) (hd : 271 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 271
    (checked_triple 2 2 4 271 triple_2_2_4_271Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_277Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 277 24 24 [
    "pKXNiLxYNYDWjDPWgBBIDIEKXxZZxhY7fuwfcaLLUXsLbqzMbBUHqa/iEN0DZjbFLifDS/ZJ"]

def triple_2_2_4_277 (d : ℕ) (hd : 277 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 277
    (checked_triple 2 2 4 277 triple_2_2_4_277Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_281Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 281 24 24 [
    "m4GGJXAUZmqFDDJaBcPqZkCA+qhYaFbhGnBDCqHB4MlDM0yT+BE5SQXxOqTWSDC6wZ8ih5ai"]

def triple_2_2_4_281 (d : ℕ) (hd : 281 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 281
    (checked_triple 2 2 4 281 triple_2_2_4_281Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_283Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 283 24 24 [
    "ijAg4YhiAfjerCizaYmzN2KcVRISScbTPP0blbhbqGWafwBiXQKShQ1Tg0JSyxBmRjQ4NDwK"]

def triple_2_2_4_283 (d : ℕ) (hd : 283 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 283
    (checked_triple 2 2 4 283 triple_2_2_4_283Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_4_293Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 4] 293 24 24 [
    "caC0BDxBEe6O3pZvpghSZD8T8CHvgHFRLYJJAMb6pYgJLMZTpzPSKWKaKPoFHcTm7b4gPP8G"]

def triple_2_2_4_293 (d : ℕ) (hd : 293 ∣ d) : Entry 2 2 :=
  sieveEntry 4 d 293
    (checked_triple 2 2 4 293 triple_2_2_4_293Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
