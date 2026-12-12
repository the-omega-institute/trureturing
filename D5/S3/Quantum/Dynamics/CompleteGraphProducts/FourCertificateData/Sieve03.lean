/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve03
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

private noncomputable def triple_2_2_9_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 9] 17 54 54 [
    "KA0NCgD05CDlRVcDBCpYPTR5gwwB8EJSQcas1TRAChKNcMAhVaADhxalVZZEMRJMEvgilIrFccCjxKsCOVyABIkRwK"]

def triple_2_2_9_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 9 d 17
    (checked_triple 2 2 9 17 triple_2_2_9_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_9_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 9] 19 54 54 [
    "nDTqMoEjIaFmQhABRY5MripIExhSsgtUJ0KEYkIJhmLRaLViEdGRasKyUZxIPAjUWuGj1Opy7VIDSotaynSWkulhJX"]

def triple_2_2_9_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 9 d 19
    (checked_triple 2 2 9 19 triple_2_2_9_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_9_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 9] 23 54 54 [
    "WahVtPET1oVDNQqNAFVjjCY0WUCTOkpazgmDEMcSjGL4QF2oiIJX1EZIbFgKlm6koAxrZkLFNMPL3cUDl6MSeFHNiq"]

def triple_2_2_9_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 9 d 23
    (checked_triple 2 2 9 23 triple_2_2_9_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_9_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 9] 29 54 54 [
    "Gp24MpsFp2WT4sH4UOQCwGWCjL1W7koXAFWZAyOI43S24mHrIKWIXLR8CoZQAZeptIhFOA1aadML1uemBwOV5X5URs"]

def triple_2_2_9_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 2 :=
  sieveEntry 9 d 29
    (checked_triple 2 2 9 29 triple_2_2_9_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_9_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 9] 31 54 54 [
    "ziBqH27LfqbBlknK32sRKThUL8HI4t6RshIbQp21os02Dy1pTnlgAPSwLPE0r1Lal4TPNJbAyDMCg709BgVCT94SBv"]

def triple_2_2_9_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 2 :=
  sieveEntry 9 d 31
    (checked_triple 2 2 9 31 triple_2_2_9_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_9_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 9] 37 54 54 [
    "QWHFEiYNLAKUCfMNiCBThQGiBjWHWeUCASJGWOjeCZSSeQUBchNVjOLXJRVMPWeAifdYeJXATgGedEiVdPZiLRHkhBfGEFSDOOLhgJeBGETP"]

def triple_2_2_9_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 2 :=
  sieveEntry 9 d 37
    (checked_triple 2 2 9 37 triple_2_2_9_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_10_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 10] 5 31 31 [
    "CAAAAAAAAAAAAAAaAAAAAAAAAAAAAAQ"]

def triple_2_2_10_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 10 d 5
    (checked_triple 2 2 10 5 triple_2_2_10_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_10_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 10] 17 60 60 [
    "IyYEcLRLoGozY8OKygYgFGB8KKQ4MWMIA5QumAJMsHrxCqwgVIjQp0YnEstKCTp0APUpRKjlglQrXgQGL2LJcGG6hOukL4IGCzNg"]

def triple_2_2_10_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 10 d 17
    (checked_triple 2 2 10 17 triple_2_2_10_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 5 22 22 [
    "KKEDLMEgRCkLKEJcLSYRCk"]

def triple_2_2_11_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 5
    (checked_triple 2 2 11 5 triple_2_2_11_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 7 22 22 [
    "DcMzOoibahjDVdsjNFUL1x"]

def triple_2_2_11_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 7
    (checked_triple 2 2 11 7 triple_2_2_11_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 11 12 12 [
    "DAAAAAAoAAAAAAAM"]

def triple_2_2_11_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 11
    (checked_triple 2 2 11 11 triple_2_2_11_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 13 22 22 [
    "LfZVhVKwWAKrztZS7YWpJg3p8qUiXA"]

def triple_2_2_11_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 13
    (checked_triple 2 2 11 13 triple_2_2_11_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 17 22 22 [
    "piSwCGwKsUvAMEWEwiBdr0o1Qsl6hYKERBBKH"]

def triple_2_2_11_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 17
    (checked_triple 2 2 11 17 triple_2_2_11_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 19 21 21 [
    "tjyAemA0EBPEJakBgzoiOAkwUxDKgWKUxBM"]

def triple_2_2_11_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 19
    (checked_triple 2 2 11 19 triple_2_2_11_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_11_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 11] 23 22 22 [
    "Gx01StQjCPASxCPp6cAewWURToHVGfq6k8YhC"]

def triple_2_2_11_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 11 d 23
    (checked_triple 2 2 11 23 triple_2_2_11_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 5 71 71 [
    "QZgCSYYRMCbSjgECDhYTZgKQkTkTIYQIaAjLKDUQCDLiRYERTDRJkkDibDRBiicCBDCRDYc"]

def triple_2_2_12_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 5
    (checked_triple 2 2 12 5 triple_2_2_12_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 11 72 72 [
    "TWBUmFyMFKAGCKBqRGgRSSpQzBFRiCKgTWAaRFEASQJCRIARAKHIZejqSMQcTA5JUdSk5I4BBV4IjqaiqpTS4hKAFqWCIWgq"]

def triple_2_2_12_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 11
    (checked_triple 2 2 12 11 triple_2_2_12_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 17 72 72 [
    "uEDCajGr5cPjr9WkDR4YnmSlaQCM5SMWJAQPSgQKkWbhSBXiUKnFyBJmFo5et3gAgF4AyYIFDiOBzYQMwnL4ELF6cWN2xpeqjpBeq3A8EkiAOGL1r0gHFIUS"]

def triple_2_2_12_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 17
    (checked_triple 2 2 12 17 triple_2_2_12_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 19 72 72 [
    "gRSNMKRxIQyDK1KgXUQAA4JKiyEbYIlzgESpkKacgk4pCtTSWSlhK6krYBwUhjIecxl0tMElRUkAIqlaKhEoEmSDChPIMJijHQIYKmUecrBr0YNyRZKCVDAP"]

def triple_2_2_12_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 19
    (checked_triple 2 2 12 19 triple_2_2_12_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 23 71 71 [
    "oZ6ZfGBKJnJE1FtTrQSIS1gAUWzK8WJqYqAU7McMFziYeTZw8gBk5lInQKgeQViksPniCVOWLQgkl1JjPEMGhBR1VONFN0IBTQailkVJCnoSMjVl4ZJxXsC"]

def triple_2_2_12_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 23
    (checked_triple 2 2 12 23 triple_2_2_12_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 29 72 72 [
    "Frauj6xxA0ZkBWd3a1AeaBKV3nZxJIoVDFVNHOuPi8RnZtQcyqATIxZA4eAbKuchmsYoAYQd5OE4RQkvYCj9SLN4KfaMXEktCGito8IH0kzIqFg2pY1g8rmJ"]

def triple_2_2_12_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 29
    (checked_triple 2 2 12 29 triple_2_2_12_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 31 72 72 [
    "XfdszJ8MNbH1tR07OZWK6IALg6OojPTWAIRhXxbZkS+1EuQG0JFZNFt7pox9CSaCxaeUHVDbQ9oQksfk3JaV2qRL7SbkEZXKfj9UN8ZRfsbEA92lsOVhxjiR"]

def triple_2_2_12_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 31
    (checked_triple 2 2 12 31 triple_2_2_12_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_12_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 12] 37 72 72 [
    "ijTXdCUYZWkHfFMVCYNWeiZdMcRDRKgNGNUQGZHDJZGUhJYiRjhGhhNRbJOiLCkKBBZaEHcENIjTgdfPLXEJYRabdPWXbkFLhZbgeAELeFQaQIbiAeWGZEGVUPWUBBGFVHPKZScQJJDMkaek"]

def triple_2_2_12_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 2 :=
  sieveEntry 12 d 37
    (checked_triple 2 2 12 37 triple_2_2_12_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 5 78 78 [
    "IITQEJiACiAMEQaEhKIaTkAZAgBSQLKMJQkYZgRJITQEJiACiAcUMgbjZQRYJQEbBQYQLKMJQkYZgR"]

def triple_2_2_13_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 5
    (checked_triple 2 2 13 5 triple_2_2_13_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 11 78 78 [
    "phCWhY1BjIToANIejN3dmYEeSUTd2VVM6ZREQCohUZ4BYmFECpUMZGTI3kSB6M6RgpRRlG4ojMmY2UBNoZWdQmJOXBJl6RZApZHglOKK"]

def triple_2_2_13_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 11
    (checked_triple 2 2 13 11 triple_2_2_13_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 13 40 40 [
    "EAAAAAAAAAAAAAAAAAAAAAAAAA6CAAAAAAAAAAAAAAAAAAAAAAAAAB"]

def triple_2_2_13_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 13
    (checked_triple 2 2 13 13 triple_2_2_13_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 17 78 78 [
    "w3L0IlhC6OMnKpUiEoIaATAEQPTrMQv0ytGpzxkENVgxeimQRcMlJ9KvFyoKFng8GFEqBDuyiwMD26tWpHwVQpHMAHMQZ9OOjQQUnQSpMMygIQgGyALOzRkGJ17YGjCCmY"]

def triple_2_2_13_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 17
    (checked_triple 2 2 13 17 triple_2_2_13_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 19 78 78 [
    "t4LiGh4r5iHyzEOpSCMQxFy9KHG49CtySEStnAMYIxJOYx2LBhAwg9cvgYwaE1hENGEEZOPEsEQqB09UCpAkajkRGiADQ6IIhj8SMI4AVKTxlKGSg9eAABGMBXiAXyzQqQ"]

def triple_2_2_13_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 19
    (checked_triple 2 2 13 19 triple_2_2_13_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 23 78 78 [
    "opk4eJzSUZOVoYVQDAxgT3MWWBoYSjvYIgotDIEjoRosAkWsSjGRNCpsmTwcCFEdmPI90SKr4hqNzcQMFLwlWsykWFAYbERzwRyIWRkSIRZrOkpSjJbqFrNlUHaRRr0sSC"]

def triple_2_2_13_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 23
    (checked_triple 2 2 13 23 triple_2_2_13_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 29 78 78 [
    "pl6tsNcyaH2oFmdzcJsMPlzYfRWcaEChLA3XgCfsTXIX3LyxukXMFbHW7jukUIGuYXnc74Gqlzj8J/CFLYK3ONLbNqHUoBlq5WR1HFJtmuriH5IINNVwL+mqpkEPV48NP1"]

def triple_2_2_13_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 29
    (checked_triple 2 2 13 29 triple_2_2_13_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_13_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 13] 31 78 78 [
    "qbuFrs5iocOrYmVlWOyBboOUfOKBjxH/d2y8AtP3H+G9IJm3DYvBTPJrlfleUGlb33AWlTuo8ZNmyNitLFObWBbnUBtMfZCK/GhLZhwUT5wN/ckICB4kDPN8lCqUJauGrC"]

def triple_2_2_13_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 2 :=
  sieveEntry 13 d 31
    (checked_triple 2 2 13 31 triple_2_2_13_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_14_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 14] 7 15 15 [
    "DAAAAAAaAAAAAAY"]

def triple_2_2_14_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 2 :=
  sieveEntry 14 d 7
    (checked_triple 2 2 14 7 triple_2_2_14_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_14_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 14] 17 28 28 [
    "hWi0YvABVCqQ6RSNnA1Ek2D5gvAcgaERBIer3ZZYoXABDpH"]

def triple_2_2_14_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 14 d 17
    (checked_triple 2 2 14 17 triple_2_2_14_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_14_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 14] 19 28 28 [
    "rWCkcDS0wOCH7MknkKSgkBs4KCgIcGGnohIkWMacHl8JJvG"]

def triple_2_2_14_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 14 d 19
    (checked_triple 2 2 14 19 triple_2_2_14_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_15_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 15] 5 46 46 [
    "CAAAAAAAAAAAAAAAAAAAAAQDAAAAAAAAAAAAAAAAAAAAAQ"]

def triple_2_2_15_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 15 d 5
    (checked_triple 2 2 15 5 triple_2_2_15_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_15_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 15] 7 90 90 [
    "OdlTLUyWbiCWQFdqSdhmeW2CRMitGNEk0TxoG1Cyc2boMdRpya1m0SuG0wybsKseYWzgRVjyktlxZWZVgCUDTOSJgu"]

def triple_2_2_15_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 2 :=
  sieveEntry 15 d 7
    (checked_triple 2 2 15 7 triple_2_2_15_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_15_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 15] 11 90 90 [
    "qCImJdIJCiUBzZwoUAjk5gpalWEZzYXQWcRp3kZqVpmF2pkUXSqiSkklIM1IFBRgoVhNTEmAalgS2RzMzdBKDhglHBGSAU2EXVlYHEKhUMadhpzkFaKZJInU"]

def triple_2_2_15_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 2 :=
  sieveEntry 15 d 11
    (checked_triple 2 2 15 11 triple_2_2_15_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_15_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 15] 17 90 90 [
    "uWglaFUSQCkGS9QlGgMCNl4dCH2ZoWsVKZAmxyxEFwCNQuC50AhiwlAQVwJQCXThUNyQIIBB8wENYb8gOxLFaBoYhEOIIUaw1AgapxQVWr3KQAGkK8aOixsIhRTheBwLJANDpgeoSw8MBIDhgEUb5Q"]

def triple_2_2_15_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 15 d 17
    (checked_triple 2 2 15 17 triple_2_2_15_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_15_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 15] 19 90 90 [
    "uyaROPVwlWEnBqYsiatMgXx8QgQoQGl37pcQXwINujCAJpBQcksQRkSj4xMGqgpBamlYJODmbANCZrNUw4LIajgjFTJZs1cAY8NQBFgpIso4VWi4gxWSYTkMAAYRKQZKyYE1ARIHHaBWIRSkGEoh8Q"]

def triple_2_2_15_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 15 d 19
    (checked_triple 2 2 15 19 triple_2_2_15_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_15_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 15] 23 90 90 [
    "SargUFEFAri0oqkyxj1IURJeANnoeCtZUKPMY78IsqryOTThGIDW1hiEz70MVn5NYSl8VSWlS1GVWc4MDHDUQP1CZo0VqGPsXCckoRSEjtIMZpEKYZYj5qaegpwmcxXUWbWlg4UMkSUon0RAfmUK5K"]

def triple_2_2_15_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 2 :=
  sieveEntry 15 d 23
    (checked_triple 2 2 15 23 triple_2_2_15_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_16_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 16] 7 95 95 [
    "McuqNGqIAMelMkZxQAWYhZapk0j1LtyBaarxbQpLIjKAWskyrixJjwBDojKtrVQJe0uetUyRGdBoBRmGtJsKBrMFNeFQz0e"]

def triple_2_2_16_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 2 :=
  sieveEntry 16 d 7
    (checked_triple 2 2 16 7 triple_2_2_16_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_16_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 16] 19 96 96 [
    "FRIUULybkWhggscwRKSgF0LgYQYL5atEwIcKUDpUQ04hAHXz9KonB8EN4D2ayVTpWKgSKXOEURgPS8peg17JjtB8Iav3a0CsjANYSD8JePpxsMrhosQskxtkiYSJAM2CBVB2xIKiV4tWFx6cEHwpUEm47IfBpKcC"]

def triple_2_2_16_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 16 d 19
    (checked_triple 2 2 16 19 triple_2_2_16_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_17_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 17] 5 34 34 [
    "ZIDakUDicJEEQiIYSaIDakahThUckQiIYS"]

def triple_2_2_17_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 2 :=
  sieveEntry 17 d 5
    (checked_triple 2 2 17 5 triple_2_2_17_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_17_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 17] 17 18 18 [
    "OAAAAAAAAAAAAAYNAAAAAAAAAAAAAc"]

def triple_2_2_17_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 2 :=
  sieveEntry 17 d 17
    (checked_triple 2 2 17 17 triple_2_2_17_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_2_17_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 2, 17] 19 34 34 [
    "pzwYKRyLxaMRJNQwl0RaL36MgAJUOUHnTiGQB6pQn2LlUnwhIMiB5BKvC"]

def triple_2_2_17_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 2 :=
  sieveEntry 17 d 19
    (checked_triple 2 2 17 19 triple_2_2_17_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 5 27 27 [
    "kKSSQARJMSYYDbKUEMSJkQMMDLI"]

def triple_2_3_3_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 5
    (checked_triple 2 3 3 5 triple_2_3_3_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 7 27 27 [
    "oA0lYSF0DDqVhLEgizATSeIwGYV"]

def triple_2_3_3_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 7
    (checked_triple 2 3 3 7 triple_2_3_3_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 11 27 27 [
    "KAWOqJRJTMnoEpTiYWDAFVKcUajERUAFVmXM"]

def triple_2_3_3_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 11
    (checked_triple 2 3 3 11 triple_2_3_3_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 13 27 27 [
    "JFpaceXV3ohGCHoCXdZtGiAkbS6VoErdQSDN"]

def triple_2_3_3_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 13
    (checked_triple 2 3 3 13 triple_2_3_3_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 17 27 27 [
    "gwoBauH74gqSS9YjDIMUCkI8Wo1pRAjnwdQpGDANLxD2g"]

def triple_2_3_3_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 17
    (checked_triple 2 3 3 17 triple_2_3_3_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 19 27 27 [
    "R0i0AORqcOEBZwQMhc5CyloMgEhq0kJyaYKNBoIZMATRk"]

def triple_2_3_3_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 19
    (checked_triple 2 3 3 19 triple_2_3_3_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 23 27 27 [
    "NTomkNVI6QxoSOTiDK5gQgquqyHJJDqEraGRVjaqI45Bk"]

def triple_2_3_3_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 23
    (checked_triple 2 3 3 23 triple_2_3_3_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 29 27 27 [
    "ZH64WkC7mK31Cpa8CnRfZ6OFaKSEZX6lAhOyiopGRKRMD"]

def triple_2_3_3_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 29
    (checked_triple 2 3 3 29 triple_2_3_3_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 31 27 27 [
    "CdYXNU1BXKXC78cRY0a64Ckr67Z7lOviY1bclkkzZae2u"]

def triple_2_3_3_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 31
    (checked_triple 2 3 3 31 triple_2_3_3_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 37 27 27 [
    "RUPahSIEOYKbFQBFXBWVKgiMEMXEiHfkWNQCZTSPXSIKdeFCbBKjfH"]

def triple_2_3_3_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 37
    (checked_triple 2 3 3 37 triple_2_3_3_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 41 27 27 [
    "mOfIldQNmYNmobjMJVAQNSdgWlnHNUCGCCnJOjeEGkOQZBheYAWeCB"]

def triple_2_3_3_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 41
    (checked_triple 2 3 3 41 triple_2_3_3_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 43 27 27 [
    "cUKDfqbfLZhGHZHXXWFjLKYEGAWfDXphcOKnepDJqFADFUoJEffoAg"]

def triple_2_3_3_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 43
    (checked_triple 2 3 3 43 triple_2_3_3_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 47 26 26 [
    "AkTGLEeBIVLBegTSITjKHYMDusBWJjsTtaHXGespbGGVXDBKNWYZ"]

def triple_2_3_3_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 47
    (checked_triple 2 3 3 47 triple_2_3_3_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 53 27 27 [
    "bOnUKmSKPwKzniIDvLZmWbBhsasAZcKCIDazVNALvftwHczaaMXfof"]

def triple_2_3_3_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 53
    (checked_triple 2 3 3 53 triple_2_3_3_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 59 27 27 [
    "uhUYopPGsG1rhRYmTaPeyqvz0dhb0TeRiDrSMdroteDHZdrV5UYhPN"]

def triple_2_3_3_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 59
    (checked_triple 2 3 3 59 triple_2_3_3_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 61 27 27 [
    "SSyzDUZmbirg6lOlcdPNmNjAnqTaZWiIaKczHGkptoRLAsow0P7LoV"]

def triple_2_3_3_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 61
    (checked_triple 2 3 3 61 triple_2_3_3_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 67 27 27 [
    "9CiripAfudh0hXEWsIlKg54BB1BI7MRqBBL9GAsBQcuu9qWqJeYkyHrbjo4iAsY"]

def triple_2_3_3_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 67
    (checked_triple 2 3 3 67 triple_2_3_3_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 71 27 27 [
    "GqMKWlAyooTEMFBYEoIxAEyw7WrIQawjXnAIaFA0LbjM06gmL6aE0DoWgI66XnU"]

def triple_2_3_3_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 71
    (checked_triple 2 3 3 71 triple_2_3_3_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 73 27 27 [
    "reJLniVIWICjxO4K2pwrNCV0igsBAKxrHNXC/R7AQiH8RgxPWDfRETDCHHSDgkV"]

def triple_2_3_3_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 73
    (checked_triple 2 3 3 73 triple_2_3_3_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 79 27 27 [
    "ga1C3GBUIqokTa6e1ISrBvG6oWOY3aOECRiMOqaiEMXglyVpl0UN8TPU4QUiRAD"]

def triple_2_3_3_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 79
    (checked_triple 2 3 3 79 triple_2_3_3_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 83 27 27 [
    "XolMGGN0YyZ1PUMWez2rdFN5EVCPtetwkPKNuhICJTNbok0raOAYBKooGEuaiES"]

def triple_2_3_3_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 83
    (checked_triple 2 3 3 83 triple_2_3_3_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 89 27 27 [
    "DDUsmxqlYwY2uKpaeaHWCjIIpoOASFYr1VUaAdqWAUOiS5DWZRQMLGzHs+FFGWf"]

def triple_2_3_3_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 89
    (checked_triple 2 3 3 89 triple_2_3_3_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_97Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 97 27 27 [
    "QnJi10td4w94RkzOk5EjbvgFrFIIggMbE3OOaIQInebgdZ2iRkweIaseKRQJa2L"]

def triple_2_3_3_97 (d : ℕ) (hd : 97 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 97
    (checked_triple 2 3 3 97 triple_2_3_3_97Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_101Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 101 27 27 [
    "XGL84JStyFe7Pp/aOwxWFmCN7ktUlW5CHBjXGVSLuqZ7xtKxsaG0CayPkwOGUHn"]

def triple_2_3_3_101 (d : ℕ) (hd : 101 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 101
    (checked_triple 2 3 3 101 triple_2_3_3_101Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_103Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 103 27 27 [
    "Jx1i3EoII/cUoKIq85VTLy8J8VQvayyqn3G8MVlk4CHK2IBGPoM3dpzGDLPR7ho"]

def triple_2_3_3_103 (d : ℕ) (hd : 103 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 103
    (checked_triple 2 3 3 103 triple_2_3_3_103Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_107Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 107 27 27 [
    "kctQ0krmC0MVuk0Kgdo6VBu5wDVqNjcj0jqlOENl4hnG0bo6pXGKUtFQvK59RLN"]

def triple_2_3_3_107 (d : ℕ) (hd : 107 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 107
    (checked_triple 2 3 3 107 triple_2_3_3_107Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_109Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 109 27 27 [
    "JCOQL2RtUu91ponShdw0qTmNFatxWWilL2zdxWBzVyldKGLZoeIhUjYTmtyRckg"]

def triple_2_3_3_109 (d : ℕ) (hd : 109 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 109
    (checked_triple 2 3 3 109 triple_2_3_3_109Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_113Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 113 27 27 [
    "RzCp7S4MEzMiYJ6iUdrhwB+pe4nRVD+KIsoGWPBMotk1tKW6drlmVVBHelWzBmQ"]

def triple_2_3_3_113 (d : ℕ) (hd : 113 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 113
    (checked_triple 2 3 3 113 triple_2_3_3_113Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_127Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 127 27 27 [
    "LNAKpP8mMyd6PMxaLyL8hmwSJ+SyfsUJ98fn8yM/eQGq4MwuvJghTVo2131CG9a"]

def triple_2_3_3_127 (d : ℕ) (hd : 127 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 127
    (checked_triple 2 3 3 127 triple_2_3_3_127Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_131Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 131 27 27 [
    "DgFgjAwFbtzb3JTczlwQkADXE5CBilEX9UHZ+ZlBr83ZB0gb5x3F+kkFrA0LcR1TshAajcQU"]

def triple_2_3_3_131 (d : ℕ) (hd : 131 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 131
    (checked_triple 2 3 3 131 triple_2_3_3_131Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_137Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 137 27 27 [
    "IUBaDuVUyBTTbxAXmhleg8BRY93JAsXOlRQX69lQldGJStiJ+hwSDhHRVJoD5c2fT1wbScoF"]

def triple_2_3_3_137 (d : ℕ) (hd : 137 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 137
    (checked_triple 2 3 3 137 triple_2_3_3_137Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_139Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 139 27 27 [
    "CGniPE0FcsyIuhBIKkkQ1AmagBWMR1xXDuRATQjAYoxYECVXQFYXVIiFNAhBy1ALRoRXEgTR"]

def triple_2_3_3_139 (d : ℕ) (hd : 139 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 139
    (checked_triple 2 3 3 139 triple_2_3_3_139Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_149Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 149 27 27 [
    "odUGwlmhuh2bGOBKVBEh/sHVQ+IebwBDYlIXbdwYu0WHCgjUdA1GR8oUHBHU9MGjsUHhpZwZ"]

def triple_2_3_3_149 (d : ℕ) (hd : 149 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 149
    (checked_triple 2 3 3 149 triple_2_3_3_149Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_151Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 151 27 27 [
    "PoykhkmkCoSG8plQ7kQgRGheiRWa1xnVJVxb6NECS6oIklCDp0lLMkndXg3EHVnHz0CMnEEF"]

def triple_2_3_3_151 (d : ℕ) (hd : 151 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 151
    (checked_triple 2 3 3 151 triple_2_3_3_151Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_157Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 157 27 27 [
    "OoScNUZOFSXKoAJAVWpCaZRQOxpkzZJmC1IKCmEWv4kl/JYbdpnFCsjJ9QWMf5Dh4pTj8hQi"]

def triple_2_3_3_157 (d : ℕ) (hd : 157 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 157
    (checked_triple 2 3 3 157 triple_2_3_3_157Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_163Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 163 27 27 [
    "+dHKSBwGe6Bo3ApSoZZML+IPFWmhc2HHR4HYLh1U6UGIHcWF8Q3HLS5ehp5cisDId0igJR2c"]

def triple_2_3_3_163 (d : ℕ) (hd : 163 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 163
    (checked_triple 2 3 3 163 triple_2_3_3_163Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_167Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 167 27 27 [
    "zVwB4gFDL8ho5tnnYESUzczQ49CDekhfU+gpp1ZmhAYZP60Jn5WC6oBbSOIOC5BaoowEdxEV"]

def triple_2_3_3_167 (d : ℕ) (hd : 167 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 167
    (checked_triple 2 3 3 167 triple_2_3_3_167Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_173Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 173 27 27 [
    "kJFdQARO9hCU2MwIFy3aAgal6kjgiqjg69lnTmgc8g6NAoKeYhVp9x4cP8AFeY5bmtBrwdiX"]

def triple_2_3_3_173 (d : ℕ) (hd : 173 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 173
    (checked_triple 2 3 3 173 triple_2_3_3_173Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_179Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 179 27 27 [
    "UdpqkwTahyQSpgACYSaisclSM15knahs9IUKMgjEMCzFym5Jsq0b4hHku+lNhkWCIglP7IZR"]

def triple_2_3_3_179 (d : ℕ) (hd : 179 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 179
    (checked_triple 2 3 3 179 triple_2_3_3_179Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_181Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 181 27 27 [
    "JIxnPqynWGAZWV0aqS4D4oXm0g2plMLUrIzEkGJLWoKstxGh0c0lt5jgl4JGMIFhuw0TFxZU"]

def triple_2_3_3_181 (d : ℕ) (hd : 181 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 181
    (checked_triple 2 3 3 181 triple_2_3_3_181Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_191Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 191 27 27 [
    "LB1S4ApKnAyNP5XPTImHNoCCOorS2IZhnV1qq8RKLs7JfuxBORXnz8lj7I0A96RngYpvsUjC"]

def triple_2_3_3_191 (d : ℕ) (hd : 191 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 191
    (checked_triple 2 3 3 191 triple_2_3_3_191Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_193Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 193 27 27 [
    "7kBJe0DtApSGu0lSTAjggeIT7+Fwn9Zt5WrLM9YelK3AOFIfng0rkKHkN5xYvRTQhA8SEYgq"]

def triple_2_3_3_193 (d : ℕ) (hd : 193 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 193
    (checked_triple 2 3 3 193 triple_2_3_3_193Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_3_197Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 3] 197 27 27 [
    "w4Znxw0cetkwAsQSG06v7ugrY92K+k7ZTxTTm5EUIIlCtZLHKOjhoeHWOZnhWUpUADGQ5cKP"]

def triple_2_3_3_197 (d : ℕ) (hd : 197 ∣ d) : Entry 2 3 :=
  sieveEntry 3 d 197
    (checked_triple 2 3 3 197 triple_2_3_3_197Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
