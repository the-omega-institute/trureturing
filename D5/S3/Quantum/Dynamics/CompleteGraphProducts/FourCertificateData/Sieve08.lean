/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve08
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

private noncomputable def triple_2_5_12_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 19 180 180 [
    "S3RBCilplgC07tEHgspMjjMccFjYYWP1JOOJUcNgDwDEAHSLgUSEMsatjKRkiAIkgMC0EbGXIqWoY8BeyjQUAKTZsYgjRBSMxLWIEGbBfsn0IYCwy8UllMsWMHROEN4zFiHDKiIPpcdKgRcdAB5xUcDVRCiP4hFMvBCBfFggJPtiIWUpzrdgtCa1AqCDZEjogsGIJT5SEg5IUElsdekig1Ih45NKSwJwUxBbhGkYLScsAgAVHkRcWrg5MYRjZVIKHQNKS5yYcto78YNWUhkjlglCG4L8iCliYOAUgYAJlBeY"]

def triple_2_5_12_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 19
    (checked_triple 2 5 12 19 triple_2_5_12_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 23 180 180 [
    "TU0aViqacGFrttkhpR9qnF4UKPigNPiiCQp2nJlo1wbUEooNNUyWrYKDgdtcVhlJslKtMkpWYMf0XRoEyoDUPG2cBbTbUFttmU+UUFAGSEFoSNUToyWD10xiB3EoSvCCClCqVKOhIqAIJS6NsLFIUEpDTIGTyImiNhgGUV0aAJpAI1aw30iSwpqsEvxpBdiBIeUOSUYosStmCq4x4CQDttSMrqCpl0MZcm5rSVWrZMgBDx5ECmVeKhE6wO2pAwiFhY2EHRx9sypAYiLoAIPk089c2GzZRrxMBqn6hoYGJYls"]

def triple_2_5_12_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 23
    (checked_triple 2 5 12 23 triple_2_5_12_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 29 180 180 [
    "Pz+x5DbIQamDMKGIEQZfywKgoXdIbjLH+m4tGuYw5HbR10zCBLB5smdtQdQIoIItlOyVLtKLThfnJKgEwW2YrPmdwejT9utWukcUYCefT7gYjShKHor2LfgUPyY0GlzW8mDGmgQLouBylT0lXrNzhagIhLEX3eXHxnGnvtGI5429Z3kMzG5wTAFDPxUxpHHrBPcTIQSjKnxAprbarRYzzOksCDsqQ9apuyXCZcC2BkNviMag25QAJwQ5g0FtRFdAJjmLNKYsyqXAaIndrhasVgfKtbcnzpKEBEslxKSpw1mR"]

def triple_2_5_12_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 29
    (checked_triple 2 5 12 29 triple_2_5_12_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 31 180 180 [
    "H1sFOEzMg5dhZXQx7dkzKwhX5ZxFxv9xsmw2ULTr1ixcYRW+SYyRiDvhQ2g29GHFh8SfijTCy0yVZiOfUf+RNrk9Js4kpnWBl3pQSbM7bIhfeobmE+sT10xN80htxGDDjLEzchnXg7sV7yWYdwIpZIyFu0j3Ju7Mk9EVfcIMzYLQ0QNsN8ZgAjNiUd34oJ+Vnx44MxusnmpyeCbj8GVqdUe+U+NsgRigDxYLkRPZ/ET4XPoNhTIM96gHCmL5mGc9TZekcUURta8KmExFLLmceeObduRNNEAmJ0imwTx3TPx7"]

def triple_2_5_12_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 31
    (checked_triple 2 5 12 31 triple_2_5_12_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 37 180 180 [
    "JJGQJMHNYJVdGLAGOchAZKVGYXURcWEMeKNfgVkWfJWZKJUMFEYOHFSENjiLYdiXNLZIkKARZPDYPUAHRRKSeNHHbObDTTYBFKDgbXgcNUgefJhUGDEZVThhHjeBYVGIikcFUBfXOJNUGPagXIOXFEXODRYWfeiOIIiDcWPfWBVJKXZEZBkJUTZFTNXLaTgQZPAZJSIAYRgZaciDSedNORLMCYJYEhghILDQiLdTdcYhYUUSRRBEgAkZODOCiOUDRLIEENHgIiRVRchQOYbMUjSJcAVGNCVKJMHeHPSWXARVaKCMkeWMPSObkKUJYPigTDgXHheHQjHeRKZaDWUehhURXaLDaSIOgHGjGSTO"]

def triple_2_5_12_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 37
    (checked_triple 2 5 12 37 triple_2_5_12_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 5 191 191 [
    "CAYAAAAAAADAIAAEAIAAEAQAAEAAAADAQAAEAIAACAIAAAAYAADAAAADAQAAEAYAACAQAADAQAAEAQAAAAYAABAYAACAIAASAAEAAAAAAgAADAQAADAQAABAQAAEAAAABAAAABAYAABAgAABAgAACAAAAAAQAAAAIAADAIAAEAYAAEAAAABAQAABAgAACAg"]

def triple_2_5_13_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 5
    (checked_triple 2 5 13 5 triple_2_5_13_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 11 195 195 [
    "oE6Iig2J0JXilW0QBahmhZFUKGASQeECKhFl4lmWidZSiiZECllcRKUCXenCUZDJRakGBaEWhoDhjeXSkNQYpdKMFlaZUeBUnM2RJRWoqhWd5FUNRJHQVJEqERqiSIXBZE3lSd3ZKeDeIZhETNpppQpqBEil0lFk0RVcTUkQVOlYVcQpgQCcQqlIQNEZaehCQqGRnmTFABFQmNBgwEFqZBYl5JkSRQplahpNlZ3lQqGe4IhU5Q1oCkzo5ZZmmdapyARV"]

def triple_2_5_13_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 11
    (checked_triple 2 5 13 11 triple_2_5_13_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 13 157 157 [
    "IAAAAAAAAAAAAAAAAAAAAAAAAAFAAAAAAAAAAAAAAAAAAAAAAAAALAAAAAAAAAAAAAAAAAAAAAAAAAJAAAAAAAAAAAAAAAAAAAAAAAAA3CAAAAAAAAAAAAAAAAAAAAAAAAgAAAAAAAAAAAAAAAAAAAAAAAAAwAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAAAAAAAAAAAAAAAAAAwA"]

def triple_2_5_13_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 13
    (checked_triple 2 5 13 13 triple_2_5_13_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 17 195 195 [
    "FCT5YNQqRWEF74Av2jUKmUoFetWoJeBnq4IGxr1cLGIkWjUI1CvlpBAPGMZSFzKgaNDcFSLRwFErlxABpzIxACIjEcgj4RIB2qBAhH64GwDDAZQzJ9Ktmz5UIDpoIt3DpYCH8AWwXAxKjVLxUvS6AAwk6RSJjY4MrHBlUOjCBgoEL5UDDggIpzpAfoHBheoG5ZcwBwsYLE7daMwQBcGQ7VcuRgsYFXJ5MEGclUqEiZGCI8BVIB4JQESzgGMEDgGOGoBBvBaAhhUB+OHmTpMNnA8UNAUIKtVSpAuAEqSFwIFQtl5MEkFLYIFAIRYhHh4gHlbEe"]

def triple_2_5_13_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 17
    (checked_triple 2 5 13 17 triple_2_5_13_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 19 195 195 [
    "QSISaL5KFkIVCUgFSykEBCkEZBBBVOQR6JRCZUteF2QeQHI4RaLBgUYLD0IhNzScgN3o9KxTRMGEIKxSNGB1Yn0ZhKuCB9AJFJAlHUhBisj8MKSR40WgVcJTGVABHiyhFZQnZUKAkMGNPCkMUpTT0iFjRBGs4ICUAg4sikFDKghoYIDgkJtCnwLuMLiL+WjUx8CkQ0EeBhSkkA2rECoo6EHvXidKriKNOwgpZUm2RGKMzhUYJHoseJDDFZNUTKgvnRsKHTEQEuAapYhTSOejlhNQP0A4QL5xcStgZxgozB8UhAUEXRkrYGyR4AhOAqFQBgDAk"]

def triple_2_5_13_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 19
    (checked_triple 2 5 13 19 triple_2_5_13_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 23 195 195 [
    "VAQFDwJKEUFprWqvYLZrUlkQptwyBqnScRfViCVIL1qVOODzAH1SNAX0JTAqHiABAyiLYZIUtWOuTlNSTahdklhs0eFk60Oj64UHDhEKdhx4JjR7jJRiaJQTLVIqi2qSGTmCyRf0i0FLJUKxeyFJmm1gtwKBrdoYOVsAADW1hO16opkkGByoFBxMUPjhWDSAJ1YLDEYrTVdWpyHqwSFz5FpBSLeQqFTBEk30ZdG565KWXcUasHEMaqEjVTQgMZLEhbxQLmc6aRFbqgRmZJrjHLoIUKQqAq1UJUUyimmwGplcwR6MPnIxZqjjIsYpYaxYKZEKH"]

def triple_2_5_13_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 23
    (checked_triple 2 5 13 23 triple_2_5_13_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 29 195 195 [
    "gtmhziGPlVvDDPR5o+ysugURs6bWZAKxqZhYMJuQj7iRqq1m1Mi0GH50NIAWpWecJsCrlSx4ixFJ3Zq5Uq9UuJYUnqYFHJxbMC7ornWzfrYQHrPRmYQinBNIuBlufEDmBqjSV3O7Y0ZJwFJMXJlcFu2jrmRE7NDhn8KQMFFKPELUi/KKaDhNsiLstpqzwQpIIlPDMDZYOg8MexnrwnmriyeLZNv5VGxg2M4yCqhiZQ4IkBL3CG+Qp0rZIBAkjcuFweGirQzZ1wwiIGppFkVZZ58IJQghAYnzGRKcuxIQ0KYMW5um2uSShpJ3QusEReLHiadJS"]

def triple_2_5_13_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 29
    (checked_triple 2 5 13 29 triple_2_5_13_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_13_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 13] 31 195 195 [
    "zEtVIVwMJT1BlEvUMHcL+FkuAHjCniP9bgLGQMHuXtxIAeQ4VKrOP+4mnc6EAu8se5m3wBoXlSgzV8EGoVEF14eR37qcsMuMfvwWa7VCaMwE+y4NUhnPTnIYZuYWkqDvVwLwZT76Uzo1O4ehyHz2xBhwUhi61AkM12L3sl6lCwNdjmtXO06MAYVk82EIOXuGPoCXgDaQguT0KHGulctlYOZjs6OuRzgWXuIF4gZVERR9hW3FsrtQgqj2tY2JqWDHDH29AmT3rtYlby4Sx6Ai3rvCHkCs53pUDSMjXBYiaQuScpEfFq9gxF4I49M69RqcgFvkQ"]

def triple_2_5_13_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 5 :=
  sieveEntry 13 d 31
    (checked_triple 2 5 13 31 triple_2_5_13_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_14_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 14] 13 70 70 [
    "axXw6abWapJKmaJuqQSQLIztZuHmIk3EMaoR0QrGFeCNCp2NCviRBhjNYKQuGc7IAKqEFI5iXFZBSRkAyYDZbgGlDvFvoC"]

def triple_2_5_14_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 5 :=
  sieveEntry 14 d 13
    (checked_triple 2 5 14 13 triple_2_5_14_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_14_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 14] 17 70 70 [
    "OjCOOLFB1KmioJeNnI4MKjJBcICAIcIiaAMBAQoYO0iVWICEAKI1SxQNHMdKOxawcpA6UOLmLpKAAEhgrRKwMrwI4aAxrlcoDoBNBSgBLJAw0YD2qJUJC"]

def triple_2_5_14_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 5 :=
  sieveEntry 14 d 17
    (checked_triple 2 5 14 17 triple_2_5_14_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_14_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 14] 19 69 69 [
    "PFqVMyoTtCoWTMCPF0BeJzwANGWSYGA0I5UmyTKRh2ZRUpgLEUFl7JKwgMJHs0RQUSYcwajVScUNUT9MxoAuKxkr5ayzakIlAjElPZQmYpk74YC5ZlU"]

def triple_2_5_14_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 5 :=
  sieveEntry 14 d 19
    (checked_triple 2 5 14 19 triple_2_5_14_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_14_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 14] 23 70 70 [
    "uZUegnCTSl2JFlAD3LVSGyjIdAITyERUkSoRkR6aGigiIvyLVgVizZTMxUORMVylaWlRJQFCTUOvmb4elkAYCw4QWIgWTZMF7JyqvziZpkT6FqQI7EtCH"]

def triple_2_5_14_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 5 :=
  sieveEntry 14 d 23
    (checked_triple 2 5 14 23 triple_2_5_14_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_15_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 15] 5 1 1 [
    "c"]

def triple_2_5_15_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 5 :=
  sieveEntry 15 d 5
    (checked_triple 2 5 15 5 triple_2_5_15_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_15_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 15] 7 225 225 [
    "BBFENJTukkpOxRhkkNxmSFCthjs0RWZeucxTtVaeLCsYMeFZkMbituFqqmQFzDyM2AthhwiWsiMYW1zVWAJohNzFpOlwDFpwAIRKWbwmlFmbqh0u0ogwgtNT02uUtqr22mtSejYiuKwIEyJaaVF2JJDBoOmoBkJIIZ1ehSdCkdSybOeRZC1UydjgsECsyoy0IrJENYawFtJFUIYBEAb2jWCkNNgVyZtkp"]

def triple_2_5_15_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 5 :=
  sieveEntry 15 d 7
    (checked_triple 2 5 15 7 triple_2_5_15_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_15_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 15] 11 225 225 [
    "icpZTcYVSIgilY2NpMzclckq0dmd6kCdioSVYAGZZqlZWhZMgqDRFa0BVASKyoGWpMGh0M4oSZaQJA1RDCXaTKRilCUOwphCRd3QZAGNamBKRG2QmgCFFcKYnhUJIOYBTNoEJlQAIgHFkOgQEYppwU4hkqViWEXegYxpKW0VVhxhjIDiqiSRIZmWzpqhQCUaJUFpBCzkRAFepozdRlEpWS3EqqWYBpWYlK2BXcJUXWAOoKDIyRhITi0pqkqRWIVR5lglCo4FUemkWYCe5o3R3A0QnWRGQBHcSWpRgmJgBaAN"]

def triple_2_5_15_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 5 :=
  sieveEntry 15 d 11
    (checked_triple 2 5 15 11 triple_2_5_15_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_15_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 15] 17 225 225 [
    "wlAqEvnZ5awnDFYmmJISNXLZUi1DGKMirIEwCcoQDh7xOIDSUEN46lUJC7YELgLlMBA6RAICC1QDRBAOG2QIOMwRtGEGYARHCRlIPIsFQEwYpSqCYwekzoVSpl7RMOBhFUrgo1GkjR5UEUasAMkRUQAXKkckRJdSKkBJGNm61QtCTUUoy4tEvUSBKinZwaCXjQKMDSQMhnqgKvGEZQwirxIi3RlMnWTcEQFC6auxxNIBwS4GIBEOcpDzBTQFY8MQkoBPAVpUQOBTBJNTw9WFihQeoVZBXskqQcN0RJEBUo1OiCqJIm2QgWGYysUqA8JULSJdCF2g4eN151gKGDoIIi6dMkCh1cN4RsYBRTYWQDrZOhBMQIMgBGc"]

def triple_2_5_15_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 5 :=
  sieveEntry 15 d 17
    (checked_triple 2 5 15 17 triple_2_5_15_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_15_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 15] 19 225 225 [
    "mVhJcSxhIIBEw8knQjlWqTRKZFXyBMlWRuKlTpELtVUWMlj6xGHZQkgBmpEKsRYZAoXzsWmk6kGmSzdIGWCikyX6hAHjJtIRE4VkSTThgAEgFhuVcYQwV80ckyJGRkzrJhDHxokj3YJbP4ppApS4EBv378WqALBei4BcgolhtSkCyNKNXkpinlUBNvYEBTunS8Kr3KOAHkoEZuAUWSChLpCKwJxSCYKVSRzIZUHpC5iDWrNGy3IgAFgEhIiASOOjHCsCsGkAlwhE1OKREVciCD2cGG4JQsjEieAQEWgEZzgSSyDoQOYilQjoKMWuELagETAGAGpK6aHSDhOB0RIEGBxlaFgQGMAz6RgNSJeeM0ZwCNXwQUuFUEC"]

def triple_2_5_15_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 5 :=
  sieveEntry 15 d 19
    (checked_triple 2 5 15 19 triple_2_5_15_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_15_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 15] 23 225 225 [
    "HkLSclHiNlHordEVIDlePysJEmC4BOgIRsIAh4cqxYwuOjzzGLVFIFGl1JUXT3LYZTiAtsSo0dSq302Ooi9NOGHQQJjgTINCjI9igxoWGARomQrYtODlgoNWwBLQMHXUKMpzcGQsSM1gClCQJrIl+OUap1IMnIOADC6AqLKgaSiEAFpoaRpchJyiIrQVdksnsBPWkK5k00k4snCE+Q05c1AQQCwezwDMn03Y+oA5bYktAD5aPVzZDByLOkBLc1eKrk9ChYENiPRTIAsKJaVihSRcHWcaOkKRcEjJTFDhgSWFDbLeCsXJGZIYD4omBJUi0yk0KRHBMDHEy2k1Vs1SlSNCtDFQVnIQw0AN6xeAzRbGSSJcJmsZ1sC"]

def triple_2_5_15_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 5 :=
  sieveEntry 15 d 23
    (checked_triple 2 5 15 23 triple_2_5_15_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_16_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 16] 5 236 236 [
    "EAgAABAIAAEAYAABAQAAAAYAAAAYAAAAQAAAAYAAAAYAAAAAAAAAAAACAAAADAAAACAAAACAAAADAQAAAAYAAAAIAADAgAACAYAADAQAAAAYAAAAQAAAAYDAQAADAYAACAgAADAIAAAAgAAAAgAAAAIAABAAAAEAAAADAAAACAAAAAAAAAAAQAAAAYAAAAQAAAAQAAAAYAAAAQAABAYAAEAIAABAgAAAAIAAAAgAAAAI"]

def triple_2_5_16_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 5 :=
  sieveEntry 16 d 5
    (checked_triple 2 5 16 5 triple_2_5_16_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_16_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 16] 19 240 240 [
    "HUDCJlY8gMkzQAGI2LZCDCSVisHRIUAmQpSFAB9Uiow0gi2Q+QulTtcNWT0KtjcFOuiitAoSQBjo47RWgGgFUmXqEHFjK6WRxylSlRT9YuRbYWLyTEUmFU4UAp7lYKxYJkPokFPlCEBOgVCugySB1WSnJmaDlTFaJwKaQQiMIStoa1WljDUEHJDkgOpShemypROr3rhimBzYWJCpMOrS7BaDHKcit1QmIO069kA3TKDJwagkSxZgKpBpYWJgDBdqVDNSRnCeSh2r5CkzJCgnQwwiBwCJkEX6FKpxgQGK5YQeuE6sgvjMQAyAQcaOG7NaGHKsGOQKeMxlJgUvgR6axUYFYygS2kISYoOx0BCUFAJAfroKJLjgjMIHDDckGVDUWMlz9EwjZENEhY8C"]

def triple_2_5_16_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 5 :=
  sieveEntry 16 d 19
    (checked_triple 2 5 16 19 triple_2_5_16_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_17_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 17] 5 81 81 [
    "EAAAABAIAABAQAACAgAAEAYAABAAAACAIAAAAQAAaAAAAYAADAYAADAAAAAAIAADAAAABAgAACAAAAEAg"]

def triple_2_5_17_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 5 :=
  sieveEntry 17 d 5
    (checked_triple 2 5 17 5 triple_2_5_17_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_17_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 17] 17 69 69 [
    "IAAAAAAAAAAAAAYAAAAAAAAAAAAAwAAAAAAAAAAAAA4AAAAAAAAAAAAAQRAAAAAAAAAAAAAABAAAAAAAAAAAAADAAAAAAAAAAAAAHAAAAAAAAAAAAAM"]

def triple_2_5_17_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 5 :=
  sieveEntry 17 d 17
    (checked_triple 2 5 17 17 triple_2_5_17_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_17_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 17] 19 84 84 [
    "JDa5ACRwJYoII5OOwCJLKU6JQSULAZwkrEHqohpWwU6RAEpYpUAxyBWC1SqMw2YEZqla9OizAqAvXU9cDCIoiyoMJkIIwVWCUDUKxo6IFNAsBjlhDGHsUpAEPR7lkDHR5grBCFaOijIM"]

def triple_2_5_17_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 5 :=
  sieveEntry 17 d 19
    (checked_triple 2 5 17 19 triple_2_5_17_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 5 108 108 [
    "JLiQajYEkBJjkEbichDRDRUZIiZaZBiJgIQUkMcTMKiRjUZiEaQIbcccRIhUgCSDbUAZIZbSaKIhSUDgDbRRADSAibcMTRKJciZjKcDMgQJL"]

def triple_2_6_6_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 5
    (checked_triple 2 6 6 5 triple_2_6_6_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 11 108 108 [
    "CeEN2EJaYd5MCe5l5Y6BCGDRAZheiAXGpUHZFVEhhhki1kCoHlDoKWKAKODMXNGdaVHgEShoohzUalkpWgUVnhESCOJhxgndKYHFUYQdGNyNDMkNKlKVWcDijUDgXSph2REQyQYK2MCc5lla"]

def triple_2_6_6_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 11
    (checked_triple 2 6 6 11 triple_2_6_6_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 13 108 108 [
    "zoJj4C4qEubGhpcB2UhelGJkZVEdIzRVqAYRogjRBEjpLqYNJKnSJmhAMuUtHq2Ksuac6tKl4ZooKBKZlSEubYyAkCXdLtzqkxWoCDaIFURa4RoqDiwdAVXWFY3aGl6GXGLFTiawHGoN4E4K"]

def triple_2_6_6_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 13
    (checked_triple 2 6 6 13 triple_2_6_6_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 17 108 108 [
    "mlx5KOH0tIFQaALOGxlUoGL8MlHUAHEX6MMrmyBFPCctakDSZSnwzlCvBhsAK0zsANWCZeA4CAUBTD2KoD08EEjA0cGWxYOGjwwSHAcJOGVyAdOmBYaJj7ZOHoChcHhCNcJQDZgkgYpIoQQVIH2hgWQw75MOmqJSg0AAYInIJMtSyFgPHEIU"]

def triple_2_6_6_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 17
    (checked_triple 2 6 6 17 triple_2_6_6_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 19 108 108 [
    "uYakWJDLCZv3AdgjGgZMj36UIwYEAMKlM2Cun7VaOYjZOkVMAPkRwoIHVROODpJackICWEoA8NaQxb9aM0ydYlgjFcLSoFghjjYcIUbUMNGwdOw248YMErEdhjBmADULIiixL2CAoC5GloRMSw0YMMr3qIVNCIpGv0SgGLpgIGtHhZanErlY"]

def triple_2_6_6_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 19
    (checked_triple 2 6 6 19 triple_2_6_6_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 23 108 108 [
    "L3cGaijKBIRZQBQEnaBPKT4pMP0wCDPCEhWhRVlqskx1eKUtuqwxwRNVHhSThGzJeULLgmlFNYmrhVESND8FIQCVILCJCVpz0oAeMVdAOP5I4SJCQ6gvHL5SAZKQpUy09enkLFKRG1MkSLSFAqkVZaCw8JgvAKSiJTbRFGFzuOF6jsqvaz6S"]

def triple_2_6_6_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 23
    (checked_triple 2 6 6 23 triple_2_6_6_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 29 108 108 [
    "DZ7pFLLn+0lYM7qacsYIBDwMBuEH/SPS0CKrmaQTWiTIAwyAgXRnE4AOEUkXW+YReJVpCZK6CicW9TR5tFhDJOs7e3Y7gbyHnQyNTMGFgGFeGrUictLOkTYLGG+MCDkxmwEYkr0gYj+aW4jIY5VSwc1Z2En3U+Ni4ZqmtS4BPfo0+V32odMC"]

def triple_2_6_6_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 29
    (checked_triple 2 6 6 29 triple_2_6_6_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 31 107 107 [
    "v2gCAzEpUSFiTG3emnCmxrZB9ZuD9CjtbaspMjL349Q5AOaT2O7Js12HKRoUiAyNngCtFi0h+egqoVDqaiJqOtGiPElsFAwtbt2q3hmjEHhFgHPX0LC2YcMr3sNiTsJP9EN8Qo735+EdhgzYugHZMfbXrsRVHAfqOJhd1HqEUkd+RzSpd0B"]

def triple_2_6_6_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 31
    (checked_triple 2 6 6 31 triple_2_6_6_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 37 108 108 [
    "BLFODiWJETdTRGgKFAWTRLMcLJBCdOGLecXhPYhLCIBZGMNMRhCcMHBfaWXEIhVWLOHIXaQZOcijXIUMAJRHYjQZdgPfONDEOHdXAbVKKiRfkPbJfGeTdkQkDZKRbAekDPNSDjMNRIUSDMNEKBXXJFbSUTWYNakjAIFdLPBkJiUicgHhMEVcBHhhHDQYeFYiZBdGEVLDeMRjePEHAFIggUKD"]

def triple_2_6_6_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 37
    (checked_triple 2 6 6 37 triple_2_6_6_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 41 108 108 [
    "SGUmcVFKdFDKXPbBZgOYFaPUfRdXMDNJJUHBdoBRKJZgoPcEelncLfklFScAdbYjCmWGWMICLGOBlJISZaNNbOTYmmTkdLUgZNXnaEZnRCcRGdBGaofVYfjVkLcngSNifeLBJRefJdlaDXgRNWVSfCAWdPikXHclMMklPLSdkSAETgZoFjKZbkVOnceaSiQYHiLdWWLXGPfZIOJBcnIBMobM"]

def triple_2_6_6_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 41
    (checked_triple 2 6 6 41 triple_2_6_6_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 43 108 108 [
    "cSFdVdhKoVfDCkVOMVblOVpmSmdoNobWEHMBALiLRFXEJWZikGKeWMTPgIkqgpjoAihBkniEoNbAMemiPqUGNDaJTKcLJhKVWCDobZLeaIiQfHhcBcUXGBYlnOBPTBgMPBEKPJLCXCXIcjiKNDYPFQTIEcHeclAVNdUCnKoOVABhFFqXmZcchVRigROeGDGCPUeRMmdQRFmLgqUXIJQcenaj"]

def triple_2_6_6_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 43
    (checked_triple 2 6 6 43 triple_2_6_6_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 47 108 108 [
    "KNVGYEiGHEQSFPpoKpHrLNVghkKaEkMFPFEjANNsfRhoHCEmoaGZPbCRtjgnafdDWGTjWcnSGbnZMsTMETogSQKibiAghEJdPSWtoqHIiZUWcVFjunajhnPLlRMObMhIZVFeCHKRhVmMbkjcmVGJrGGqAUNVNCYVtFkEChDtEbiOdkqekJLPPRXFUKjSGqoDmnqeKeAfHtTJQmkBbaUreLlk"]

def triple_2_6_6_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 47
    (checked_triple 2 6 6 47 triple_2_6_6_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 53 108 108 [
    "vu0XjfrdywsPFdQKlqRnBKQtUAlJszJvtTfEhTnRHMnPinQHSQQQcvpULteAaRmGnScNHbIvqVIHQVMorhzScqlmLjtLnkhTgmTbUAjewknlNOCHksUwGKSXrwVhgWTczhVQgfsYWDxj0WugHEnQxAMqcUfGCSVjHACfBNPG0eZhPvXAYuBU0YAz0QuRrMMxngIiVJEVHjKRliRNrAJmdjHI"]

def triple_2_6_6_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 53
    (checked_triple 2 6 6 53 triple_2_6_6_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 59 108 108 [
    "bhKEhndrtrrWY24qb5bxpXq5HxM3HFuzweMQwnGSDSbe0KxoVasUZSLJsgqttzWezwmafrEM16WdYKewQMNcol0VRyRiee3sY6qUmLNkKMVGG0nz0oBgcggPLKGiFEFUkNiEQlhTD1gfNOyCNdDaq5A0nmEn31zseyOgZiibS65fJxZS4lZgGb4QrcYZWebEnLhTViVqssClvemxoYXp21T4"]

def triple_2_6_6_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 59
    (checked_triple 2 6 6 59 triple_2_6_6_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_6_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 6] 61 108 108 [
    "s4opVUZ4E51LOWvWj2e0Z1JOLjEJ1T51n5qaoGwRT5W3URtD0UtygeRp4GDokwu5hwmN0AuUXj2ylnoM2lizfAqCBcAZ5dps1ATdsP4NyScrjKqoTVLK1IQnhRcR0OBSLQrh8zAnIbNP54MDzQyRRxjZoRJHDc51MiqMtmkEgxGs0HexVg6QlNeBW4ahBFGMPAo8evASCQKnEAVQnXhYk0vJ"]

def triple_2_6_6_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 6 :=
  sieveEntry 6 d 61
    (checked_triple 2 6 6 61 triple_2_6_6_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 5 144 144 [
    "ESYEMZIIgRIUZYBBkAYbkUTjcaARSQKkCjcKiKCUabQkLBEaJDKTBRAIacIbSYhbjYZikBBkDJgCajYYQLYKjgDDTbLcTcSZChRCSUkjRaJBZQSAMIihARJBiARBIUEZMLQJkIaJZIKcbCCb"]

def triple_2_6_8_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 5
    (checked_triple 2 6 8 5 triple_2_6_8_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 11 144 144 [
    "FljJ6YQKwNCdppYMVcBpmYwMVKQBnARoKhKCSMyZRhHKJplNYdUo6F2J3lji6lEaVBWoFezMxUgZREgRINHiKa0VSO0BZYZKyQleSpAdAW3gkKWWRi5I6JplCdSZGdwBRWXJqOKAWFiJIcISHYIkTYWeURmipNqSZBHMJhASTADiVVAmXSyd2hpMaQpARhRo"]

def triple_2_6_8_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 11
    (checked_triple 2 6 8 11 triple_2_6_8_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 13 144 144 [
    "QmDWQi7e0cmE5q3m8I2scGmZUt7a2tHlgmcCsSMzBCZwbgcxLWxpHOMqcqopTcrMYKkCCSUgpsHibNruyWSGiyYY5k4EnW1sBinOAqEx1xRuIZMhylxRCuMnZpUygcadSCBGHXQoMSRN2GiIhZbOMhHi1G1lju0B6xKCnYzcDwQmBVBGcQsYMeppSJZZDSUF"]

def triple_2_6_8_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 13
    (checked_triple 2 6 8 13 triple_2_6_8_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 17 144 144 [
    "DVj0UKRjUUuGCkSiAzUMFzIZABUAuIJHZ1ghlToQj24AZvWJVWDkzYSOXa4SBFJAELXDwYvW5ZMugCGQIWB2EwzQQepHTFUqnClQrAYASmAgMUQzTJgPB6xSMHKhcuGKdcGUAAhtnqcKnyCWAvgTJEQxT0AHSpsOnmYgQMnrcEhXL5aEmB+SuzaVUGXJsAPWi5cJBAmQG2T1MiTSIKwHDgYsArRaDE4AIOE4dYJXgBTBYLsI"]

def triple_2_6_8_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 17
    (checked_triple 2 6 8 17 triple_2_6_8_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 19 144 144 [
    "iIgcEhFaMiP4YAPSC0ocm3A4gIjKGTGIpAShmb8SnSjAYgkIAOxHiZSw44UgygwcghXgkIJUcMghAKGbljgAMHiJIJC2aQEvBR6SkDcJRqWEtMj4SNYhG4RcQCYVeR4o1IITrZKil5IVHUDoMjjBSeGVxoKKG6QgAFyJcmBZBfLkU8IIx7paFwTGXt2hQeuBk5QSp8IPEXCFkvwCoiyjSFlCUUxKRzioeuR4RgoAxhapBQEZ"]

def triple_2_6_8_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 19
    (checked_triple 2 6 8 19 triple_2_6_8_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 23 144 144 [
    "BhwikqTNNgGqE5sujSimBoj2KD3iCYxBF0UDhiMRrx5Yek6salJWi4UEaVkiiKZWAMVUwENlY2cFAdUQMSAAeqQEqQqCwRnq1oAHo4L1YCCJWl2VrBjSmZMT25UcUjEpEdLj6IFy0QdQVn0QbRpMuKCkl5Yri54WWYrAhCixokuz0aLKUVAHAhA0cMLhMcizDOoVJ8tWn16MpQKk5SERU2ESjK9UzB5Ui2adEcMTp8GuIVJO"]

def triple_2_6_8_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 23
    (checked_triple 2 6 8 23 triple_2_6_8_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 29 144 144 [
    "O+sONoW2JU2bCUfGzGua1HEPgP+sin1D/oXmgI743iF5mmWLiHqXjgnqHaafSIpN5IiQd1zNjAeJ4RAe3YEPNSNogn8rFW0V61gpTA8ZUTudDcpRhW2WZlCTCBFSjtBKkTO2CA5xIRfGQuWd1cx1yUWYJcpcEbK5pkgrANZDUOlnQGtSkOGAVaRzoDJlsuB5BYtPWtF0pEk6YcshirDSjygk5QHnFQ9oxlnMAsqGbyCSKZWV"]

def triple_2_6_8_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 29
    (checked_triple 2 6 8 29 triple_2_6_8_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 31 144 144 [
    "Du00x7UHClwXYi3Y5A6ZQOhDrtIZbpqOEWD70IIqNWsq3ukW7pc2tBrCv8ewYGwYhtRKadDnm01ylIgkV/Uksa2Uz5OxS6COLWKT2d6JkbSuEZ1RpcBkcCecajeScoGx71+QH7QOd2LOez14pFeRPie0oGpm5hHDVGesS4Ad5LyQf1wcgLaketaahwGRqL01gE17xVUGCnevSyCbaK2bhhfY60aXUxC5ti+odyFXrRA9x6yw"]

def triple_2_6_8_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 31
    (checked_triple 2 6 8 31 triple_2_6_8_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 37 144 144 [
    "YTGOVjkbbKaaPPVVcOEYbQDBkVhkHEEcCVhkCTbRjkWJNVIRTZFBeHPXYCghecGVSAWIjFIeATBSbCFKQCQAgfKCDGbFQTOMeCGIUVCLLWVAhUHXEVDeKVLaCPeMEHAPRHOeMLePUOcTLhjBbkZJgECUURWWHHggSJdaUFfjCgICXddSAdJdLHPZHgeRBKUdhVDONQGbAMcWQCWNXXDUaJTeaHRdXAPkXkgMHXDMNYAWUgkKDNEiLiaScCJMAVMbjIRWgINYkLWfjPALKPeWfNWLbeXJNCBS"]

def triple_2_6_8_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 37
    (checked_triple 2 6 8 37 triple_2_6_8_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 41 144 144 [
    "jjSeaVMobDMMOegKOBXQDMCDPLbWbjKJmOQflBKBIHjTRXQFTdblbnJFTHbZDcUNmbNRiAmMKGHaiXGeETdkXERkmPLdgYVUnPaQTNIXXYLITGDbkOmCQDhPKCUfNnYTVjaIIAdZXVmPQnaRNMFWeoRCcjRRNWSVNnkJjRljLTcmcMVXBIYEXCKKYFIVjlIAOSjCLmBeniJdQaSomcKTlBIenJZMDMRoMWAeOoHMihKPAcJXaECNcPNPOkBgjjRMXiWohTENkofFOBdLKDcllAGIJKWNhBcM"]

def triple_2_6_8_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 41
    (checked_triple 2 6 8 41 triple_2_6_8_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 43 144 144 [
    "cMSKCgJcNcNMPnGfIpJTTjlMJNobbRpGcAZBfSHQdiQDWigMEVafHSRDBZMRUpHjTgAcoqKbUmCkVgLmJYEMbdDjhTQSkSHMpphWToUnDRpMNlgimaWdIAfiiKkWOPQKTYaGMkReSZcOUkLIfTHXnWZeReRTNIfYbEZFFQMTZRGggJEfiOOYDUDVUYhqUhLQFlkMARJTEHnhGHJmVQORANLLPoUjmXkOhTXjGWUdXBPekOMbJXjPXpHgBPWfCOWmYegHnAGaamZgkOjmMfeolZNciJdkhZQn"]

def triple_2_6_8_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 43
    (checked_triple 2 6 8 43 triple_2_6_8_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 47 144 144 [
    "jXhdJqaThQWlbieonNadmGTGQdJICVUDQSsWrhfomXrYfcOfZTiKEHOGSFOkdnQMpTQgSsJpUdsImbULUhHJIKmGKHaoKXQtDpZgHqTCTiFNsAgBeqQQualQtngTSOUaFhTnpoJGrbjdrPugZBckdKqJcPDUoaiOQVqkSjJjPkdfrFHpoOrRDPjsensBdjnlSQHJoAerPuMLiWEDkgUTFGItZYFehkbtQQifLNeDYoRXLLsAKPifDubTAeBHTuGYgannYiFnBEfOmoliVHOEDbTsCKGJCQYf"]

def triple_2_6_8_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 47
    (checked_triple 2 6 8 47 triple_2_6_8_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 53 144 144 [
    "JJyZUEeGXdXljWeLpnU0LQUAqbMgOiRLcrtpGrgRzfjnvpBXbgLWsDxWBepLxMLKNmOVMIgunDYuHxBvRjpeP0WAyrUhValCpyytXXIjBBvRmltqJuHzLMFsGNPsXTdzQIUsfONxMO0jWdwWkjGDNtupHwHgkJufYcNCfVNAW0dqZmTfxTihIetwYydXqfFAoaTNULJRmmuXzDaNOimiemNRbhYunXoEqhafXoXVIlIZpCTRlPfJGLoUj0SjOZXMWeXBVvYfyUTfPRMBtxrfLuUCvubJqMdq"]

def triple_2_6_8_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 53
    (checked_triple 2 6 8 53 triple_2_6_8_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 59 144 144 [
    "BTLNN2yCjSfVwUCTjoPMIwiJmQSja2vjuWPrrCXn0GK6LwrNlfoDlcOwUNfVb0vdaeTtxRRV2ULgbaLgUw1dcuR20k0FTCuv1jX0ggp0Tt6UTKOVpqVwRryGdFDyNQTjoqMR0ea6oGBFk4zf6VlhhKS3wX4RWT3VwmdjrWypqbXwHKYwUTWNFzmq2mrlA1IJtQ0dWw3vN5GcTqhMoMIGH3A1KaY4hQiuZFMTueGhdPgq3tuwaRdbYpyMiKtePUokJmTjVIi4PbciXzUMnm1Vhsuen4dbpfEO"]

def triple_2_6_8_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 59
    (checked_triple 2 6 8 59 triple_2_6_8_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_8_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 8] 61 144 144 [
    "Ns1XsOn34Yeo0WY6TWbIRjfqUiOjif0Olu2zykvokZvFkKAeTH6BC3hbPEL5TXttMYk2e5sWYqtc4jh0HM5Pe54WeBI2R6Ec0us3u8g5f8oQaUNsurGoYTffvhjD8K4Hpds2iADQG6OWtSAPkiQPihsMKNBqSRNGXRHtb08mV2h028ShfKBEUppQh8YqWWrlbT1rCYtPYuNQSTBOHRlpY5pcY5JUmTm2QtXj05FqaxxZzX1NGzy3oZvJ1gB3YRYfmJ6pxVPPHONdf4hbKQnisAd16g2yI0AX"]

def triple_2_6_8_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 6 :=
  sieveEntry 8 d 61
    (checked_triple 2 6 8 61 triple_2_6_8_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 11 162 162 [
    "zAzlhaDY6lHqApSkoNQgqJKlkMVaBMYemRQgDIqRlFGkKlaeWYHFmYUZVWXYGQFgSpJGKkZB4dzdFg6dWOZR2cWMlVKcyYlS4QKlii1RGSJQWBFSpoFoCSoJwIXSmWQaieyQHUlBZI1FnWYhZcadDdgB2QZYUggeXMjR6UoFoJiY5kVSiRmd1RgiDY5Zmo5QIJYRDOGIKhjlHlWGqdjk4lBk"]

def triple_2_6_9_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 11
    (checked_triple 2 6 9 11 triple_2_6_9_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 13 162 162 [
    "Xq7YKzSlFcgBqySiUJUylwKqsmwKkJTG0wZiYlMFaKLmlZHwseEIscwl8djR0dlB0JRK7UHeAbEMcogtFRFhGbTImhMc0YhswuDywBlIKnxNAa0FmI5gDwQAmJJq1kFKTKmaMBMzMNwcygTV8pcWLZAJlOJglQnujShZCCUSgwRsrQZeXuchjeki6ygF2Usc6plxqmHMbpGHQEVewAEz4J2U"]

def triple_2_6_9_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 13
    (checked_triple 2 6 9 13 triple_2_6_9_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 17 162 162 [
    "QFL1MAgKAWO3o5YDoBIgJ3bJKqXCFOmQD2MnX5cCmmRBDGRDJCq371eq3RhOFwCJKoVbhMFHIoOhkC9EKxqVAIhDZcOwzdalkAkQkQBseGVDANuGCOIO1IwMpGYYACEoJcQwBgWDnCiKAg7BYGzCZULRB0EQDh1OOCM8GLDB+GMYKUcmEkNGFUzdKuFLRCEzg9Am1DQUNYC9EnEadeMSZBcJnINIEGzMcCWwpQLoYhYFEC8SOmAkcKRLdeK2BtcEB44AwGQAVJQB0G"]

def triple_2_6_9_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 17
    (checked_triple 2 6 9 17 triple_2_6_9_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 19 162 162 [
    "joEtEQUEaSSUgcISQKGRj2TkWinRcIrGEMCtobFZCDL8YEF8FFLDydGmHQkYAjjwiulU0SwowEKKmr8WmUaBOw4bZQSRKMEIXMSQinEEjIpkRSiYIdONSYQagHIBlnkrRGnhLWIOiYAfmBxcCiRcVWCQgQGNG6FgP05VWxCLRKDGDIkqwJcGOIwAaPYT5OLnDVMqCB6Io4wtSCYgtiPVU0CjybNQGEAQCPJKNSIpBGAAIDKPPlqFLyQqYMjYCFHABosUmCbERGELci"]

def triple_2_6_9_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 19
    (checked_triple 2 6 9 19 triple_2_6_9_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 23 162 162 [
    "zZ40sJLTciVnjENqi0Sc2QbOJyyBeAkUEYrP4TAAgKliCRH9RLCViEEHXRsOyKIULm2aymNXc1AkTr5aUbU0QTxaVpBCaakzB9EtA5zZBD0aAikGNZjDlxQJHncgKxWY9KEkMWdJUNRFFhdmYEp8xWjmS8kiKFheqWylAQjhAVVFpJsgaVNWrjLWprwicMFF0IrrXJIGgVaeelaTYXMKVOFzmqtov3IIKSEy5IiWaVLmB6kqqpRBG1S7wGKJl2qIoTNTjyyQS1pbEg"]

def triple_2_6_9_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 23
    (checked_triple 2 6 9 23 triple_2_6_9_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 29 162 162 [
    "AqUmKGAQpzCo6YS6S4ws63Njm3DrpjTGxySwHnidVOdDkuMjYg1LEafPZ+qQPJcuc5n6CYryVa43Us4ELFMfdEsimyEx7xIS0OdgVsd4uzVVR4J0ooWoGFr208uh5uVTyt7MYGlBp1umRAIZQZd6FXm5+VcGOD1osXZYw0AwmUTrjXSILMSJwDWNoqwBSicylUm1daDT4NTaM7MHnqo0Df1FowlLrtOw4psOZiWpBothlcTClEBvfqcjhTZ0MiDTRAFf2Ei+kBBoYo"]

def triple_2_6_9_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 29
    (checked_triple 2 6 9 29 triple_2_6_9_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_9_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 9] 31 162 162 [
    "DikaacgiRBKxpZuXyq2fczuKQSlXTlcrQYaScTTf7L8GwgSrkysOTne5FZyinDFhWQFSwX9yhVmSbbpGzgAWGm3V9cOu3wdvgnPfyaxFY7rKIiYiZGNkqKWa2g0DpUjbTYwr08i6r2OLGw6YBrdsMhwbiSCmJiuf6lQZ1zMD4oxEwMQGiF6j25w3adA2W2ee0pdihioXxX5mW+Bac09wdJuimtD5P6rxajAXMnMDIdUPcSYJCi+5PzO3c49i+0S0nFerVOW0zXiljO"]

def triple_2_6_9_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 6 :=
  sieveEntry 9 d 31
    (checked_triple 2 6 9 31 triple_2_6_9_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_10_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 10] 5 171 171 [
    "AAAAAAAAAAAAAAACAAAABAAAABAAAACAAAABAAAAEAAAABAAAACAAAADAAAAEAAAAEAAAACAAAACAAAACAAAAJAAAAAAAAAAAAAAIAAAAYAAAAYAAAAIAAAAIAAAAIAAAAQAAAAAAAAAgAAAAIAAAAQAAAAgAAAAgAAAAgAAAAQ"]

def triple_2_6_10_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 6 :=
  sieveEntry 10 d 5
    (checked_triple 2 6 10 5 triple_2_6_10_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_10_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 10] 13 180 180 [
    "0KlmbZ6yxxsY6xXxsuGb4xCncOwZWdJvMCMVCRZtGJEoHTmNLxxeCP0m7VIZGxUeZuycYUCZ8qQwScLYSqIjHtkmYOJZ8YmkjwaECAJeSBjhMFLbWJVejk6JGljh0EGJLLSGGL8IiRhEKLpgCeQACTWAUW6EJsiwDdHipYIkFRYWDlhgQQWRcCqJoGIeEnAOGMIZJsbx1VYRJDbijNVxLqKLFfoZMASOMBlm3axpKxkMFL4w"]

def triple_2_6_10_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 6 :=
  sieveEntry 10 d 13
    (checked_triple 2 6 10 13 triple_2_6_10_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_10_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 10] 17 180 180 [
    "E3jxaPloReITCVekzytKsRbtAQkI0EMGKgQQSq8SthQBIpxSFKoQrZCPzxNCmnBBTAyCZAIDR4CMybQSEIQtEBojsMQQysKqAAiALWIYaIgCYcOoQ4AF4RNECDxwKmSjdgCXyEGi0qQELI48Sw2DdUKDRpQEXDlIhCMcIpBzwOqFixAiQ7haKV4tEuCzBPHXCJaQY7JerE6daLHCtUuTCiSvlpYOtRgdSFhxBJHBcoUgxhtgmBCCIEwp0Gp2qAeI1TZGHnRdYoThdgQ3ztMOjYVSQFxhOQyw8gjEoEIJRoVY"]

def triple_2_6_10_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 6 :=
  sieveEntry 10 d 17
    (checked_triple 2 6 10 17 triple_2_6_10_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_10_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 10] 19 180 180 [
    "GFxceLoq0IRFIicChcIVCyBdSIo0gWA4C5GLyZokjDwFTNQUdkkH4IOCp65ORo6xGoAKmWigMCaN5AJCOzz9cqyqRGtAkBXHHT5Cw2YEapEQ6KCA81CSghUMGxIGYshh4MSww1agjkRGHWENUFE4NQI56UQQjMxWEJgMUvnoJkvVZUCDj4MgADcwUrWQmCH0TMAQCK+SPZ6sIhkLoajgLCKnzrRYnoJpKkjTmSIkRFYFpE4ghhTyikSitIjyQ9QuQQeCtXyNGFGMegQJKkaNEMygKAiNGAjqFRmW4hcnHQge"]

def triple_2_6_10_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 6 :=
  sieveEntry 10 d 19
    (checked_triple 2 6 10 19 triple_2_6_10_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_10_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 10] 23 180 180 [
    "NFCJSJaTiQmgsEjkKoMsiJLdWKQx4kJZd9IlGR9WnVoxS250oCSmZVqJHExKkSICKQiB1gvjxlehjpQSnqdVOGAS+g0jt8giG4VmOgCBnLi1gaLrEMY2gRFP2TreMgaFGrBU9dSEwRNeWY1OcjIROM1x5MLFDVdOrqqxYPCoFFTktkCDQbJVFFJcCL5QimIA6wCLkp4GvVxNBrjKRhpk1ckUSAKdVRauQLVhdSAHx6qWptoCqBY6W0ot2c05soMyYiyOW1xBrFKVOQMUJgogQ4NCrZggOVASqIsXgpgqR1po"]

def triple_2_6_10_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 6 :=
  sieveEntry 10 d 23
    (checked_triple 2 6 10 23 triple_2_6_10_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_11_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 11] 5 198 198 [
    "DEBaBESUbMZJTbjbZhQQRhgLkJjZgYQjbCSRjDDCgbRQYQZbabEUgEIZYCjAZTAkMCZRKQZQEJMECSAIgSJAQCkQhMKTRSJIZgcACDhDCJKkajbMkUkjTIILTSYRBThEQAMEjBLEYMQUjEgQIcTgiabaihhZDjAThYKZYDSChBkiKiLQkAQYkSAgEbgaTUhikSQKYL"]

def triple_2_6_11_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 6 :=
  sieveEntry 11 d 5
    (checked_triple 2 6 11 5 triple_2_6_11_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_11_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 11] 11 188 188 [
    "CAAAAAAAAAAAAAwAAAAAAAHAAAAAAAAAAAAAACAAAAAACAAAAAAEAAAAAAABAAAAAACAAAAAAEAAAAAAAAAAAAAAGAAAAAAgAAAAAAgAAAAAAAJAAAAAAIAAAAAAQhAAAAAAAAAAAAAAFAAAAAAgAAAAAAgCAAAAAAGAAAAAAAAAAAAAQCAAAAAADAAAAAAAAAAAAAQAAAAAAAIAAAAAAAAAAAAAQCAAAAAAKAAAAAAEAAAAAAgCAAAAAAD"]

def triple_2_6_11_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 6 :=
  sieveEntry 11 d 11
    (checked_triple 2 6 11 11 triple_2_6_11_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_11_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 11] 13 198 198 [
    "kcAQGIDaWEDhLuGp8gGqzgFT2m8NZYHVAJJvCaISIUZxUBhoko7GbtMwWWaNxqcoCf1YqEFRVdxVZiCG3AEYjhnVjpKgFPVGyJysstksIvAtbNVYDnVmVpAn0EWUzosRZF4pWyAUBknGxuXpkSRZypha3pjUBhCf4OgMwx4wIVEhLZVlSSqBIBoYrazd4GBe4gbqKsZtEF7EoWZNIF5t1U1g5oKakg5UxZxwBiFLSWAH5FwGBVkp1JkIEhwJbZqRVhnuCZ5g"]

def triple_2_6_11_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 6 :=
  sieveEntry 11 d 13
    (checked_triple 2 6 11 13 triple_2_6_11_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_11_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 11] 17 198 198 [
    "tHBBWmgKRArhRYQoHS4KDXLQYAA0kOQ4osKMCJdWtTBteFUw5cuULtQh0JRKv1SkUDEQBNhSRcCAG4UclCAVGESJBSnU5BIqXL4OPF5gUEk5QWEF0pSqhQlKmTZgYOFB5CtTYkaOAIcYKiBZGQ3QEQOEKgCHAUFGE2YEGJSKAYlnDmAsVpVCBSoZOLD6lUAgoAHCx6wOqEc1eoShNCKzRQSG0wVOmxCJIBwYcYGnYJWlkQUALThIKNozYOizDxOKkrYWAHa8YQyQMOH4hdamH7YGB4L1UkBcIYGEKpQiC6QEKAAVWsnr5OJ1BiaqWD1QFQihOv15gO"]

def triple_2_6_11_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 6 :=
  sieveEntry 11 d 17
    (checked_triple 2 6 11 17 triple_2_6_11_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_12_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 12] 17 216 216 [
    "jzwZQn3TNCCoyMaA47ANghiRcD4CFGOFhkWwVjJUqVDygujJtQtXpMEnFykUl2qASGQ6EAA16VetjLwgMlywIKFcQaQzxlCM3bwQjRBqGKFbUAAnByatkCkejVBpWHGh0IqjQNUAE4ZQlxgdcjAhYENX5ZWj0hRUsFUUSB1RhOOS5tSwg5RUsxyUCDCxteNhrsQABZIKglTlMLBL8WGXKBZCGS1cNyZgKvH4sYrV7YSE0oNUMmDBIJyj1EOxagAMGYgaqXSYIC16VEFICGKhjxgYqD0BdkBLMCplTMCowR0WCzSpCMW4kaw1L9AHT6NWmzZVUH075gClJ4GHSZ9YrRCaIIWh1KqnJMIJkL8Y"]

def triple_2_6_12_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 6 :=
  sieveEntry 12 d 17
    (checked_triple 2 6 12 17 triple_2_6_12_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_13_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 13] 5 234 234 [
    "KhcbTcRCkgRkjSUiQLRbMDIERkBMCAAgkAYhDBLBBiiZYTRKbQJZIkiJahZaIBiAJghYDaMZaMhgjJhgaDbYAbIRbiLSEYhcLcQSiigbjRhMCkiiRKgAjaTikMiLBSQLSUJKRIcLkaEYCLShhSSahBSbhkAcKLJEABYAMAZTkUcTIQMTZZgIgMIQiIacMMjbhBjUBiSMCLUEYRcbkDIaLRLgkccYJZiaTEbcciUYAZ"]

def triple_2_6_13_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 6 :=
  sieveEntry 13 d 5
    (checked_triple 2 6 13 5 triple_2_6_13_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_6_13_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 6, 13] 13 222 222 [
    "IAAAAAAAQCAAAAAAAsAAAAAAAAFAAAAAAAAAAAAAAAAEAAAAAAAACAAAAAAAwAAAAAAAAcAAAAAAAALAAAAAAAgAAAAAAAAIAAAAAAAAFAAAAAAAAAAAAAAAAQAAAAAAAACAAAAAAAADAAAAAAAwLAAAAAAAACAAAAAAAQAAAAAAAADAAAAAAAABAAAAAAAkAAAAAAAAIAAAAAAAwCAAAAAAAgAAAAAAAAJAAAAAAAgAAAAAAAAIAAAAAAAAJAAAAAAAQBAAAAAAAsAAAAAAAAMAAAAAAAwBAAAAAAAc"]

def triple_2_6_13_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 6 :=
  sieveEntry 13 d 13
    (checked_triple 2 6 13 13 triple_2_6_13_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_7_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 7] 5 146 146 [
    "chjARQYKLDjIUcDcjCJTjcQZADkULabSDJjZghZJACSLbkBMhiiIEZhULCSIUBIcRZiiTZQaLjTUALIgZcEUYKiEiUhhjTCKgZCiRaMUIQbISMABiRkbbRDbgRDLaBcIkREkQjCQLiKcchKgMR"]

def triple_2_7_7_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 7 :=
  sieveEntry 7 d 5
    (checked_triple 2 7 7 5 triple_2_7_7_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_7_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 7] 7 1 1 [
    "T"]

def triple_2_7_7_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 7 :=
  sieveEntry 7 d 7
    (checked_triple 2 7 7 7 triple_2_7_7_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_7_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 7] 11 147 147 [
    "wMKBBYXKYiEEnCoACSGKzlIgQUJSiA5IiQBNidVYQSkI5kFJmGWeBokcEWpOQajmDGFKgCmmTMQFJSCQWA3dXdGaoUYhRNhCQERVyAJoIdGZDkoA2BnNqdFSGYCQjBHEqWCWIIVEBQCoJWUSIVSoKJIYFaYBDeVAZAjmkAGFCNUJ5UxlKkYBiIyI4hnO3c1QlBQV"]

def triple_2_7_7_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 7 :=
  sieveEntry 7 d 11
    (checked_triple 2 7 7 11 triple_2_7_7_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_8_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 8] 7 127 127 [
    "DAAAAAAAAAQAAAAAAAAAABAAAAAAAAAwAAAAAAAAAAEAAAAAAAAAwAAAAAAAAAAVAAAAAAAAAADAAAAAAAAAQAAAAAAAAAABAAAAAAAAAIAAAAAAAAAAEAAAAAAAAAI"]

def triple_2_7_8_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 7 :=
  sieveEntry 8 d 7
    (checked_triple 2 7 8 7 triple_2_7_8_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_8_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 8] 11 168 168 [
    "XYBKIZSgXKEFSN5lZlSVAU4RZKpkIQ1k0RmQ1oXS5VAaaqkdRAFJBRHmlgxQZFReWMgiaaJITGmOjVCYEWTORSzMaAgMJdGQ4hHEVm2JEa6UIUXRZqpd2oXaIdzkXUESUQXEAEGOEdkg3lhRnNUhYABlRCzcZckiIg4p4VJgxNmZEg5UhZHOJaEhXVoIFAAggUnVAmERWBgSRKIkncCUTEoo5hGNHMyk"]

def triple_2_7_8_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 7 :=
  sieveEntry 8 d 11
    (checked_triple 2 7 8 11 triple_2_7_8_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_8_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 8] 13 168 168 [
    "BZHioVmyCtcsQY7kUljClg4ObWpIYB7Nxy7UoQXQHZ8lHRTacJFcmFaYrNcMFO6B0I0QmI3O0mHbax1GzSlKlGgNjpFClUjkMESFhGhyqUoRqSDqcFsqaMhJZRySwG0h1gnBTqKdEOocMAZWTlClogMysiqm4Yqe7UjNYGJA4JTwGtLsRaHEDqjERJGAwIELjQYhlZgWliUCETFLHYMZGaGeITpuIuVi"]

def triple_2_7_8_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 7 :=
  sieveEntry 8 d 13
    (checked_triple 2 7 8 13 triple_2_7_8_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_8_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 8] 17 168 168 [
    "DAIYUDUREeAHoIQJjKgYkggQOjC4tUDjDMOBY5cKpz78ODzo4KMzhAIuiI5aLHyZCkUiFgBSIUEkDxBBJBkwgwGJsOIATAeA1J4SkyBtWw0ABTMj5wgskjFWEWx8INwxxMEzBBDNiJAUMA4Vcrwp9IAD40Cwi7FUpXLlGrDgwcriBcGIGUJOIFK0MrnrRWGA7ESHShVSKEShYLEAiII3yheu260UQ1IkMLnIUEjETZYsUKBHhhqUYp2plILnrsSLiahGvlxFeCQRtcPXplQinDBY"]

def triple_2_7_8_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 7 :=
  sieveEntry 8 d 17
    (checked_triple 2 7 8 17 triple_2_7_8_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_8_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 8] 19 168 168 [
    "FoK2kCyadiCiyQgRlCJXEYzMCLG6FZpwbpOwTbIRKjrBcKTZsWhCUFNFFR4gyohleyjU5OPkJBJvCEgSQoUoYLpkIimQJCinxIqSMEUlKwDyFDxDcZcwAAqCKo0QcuSDIIHkxlMJnTqcKjkwEvFEWIvl8sMEpcIgLD70iQ3ARchICKOqCLGFBmxZiIQyIZJ0CVWNTIKiHnqlCBoZZEL1o8aC5ZFTl16xGOQY1ENXA8SOms4aEDDJAAxjFSBziAZrEY5SulCGZszAIjmHkVgFGT5Y"]

def triple_2_7_8_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 7 :=
  sieveEntry 8 d 19
    (checked_triple 2 7 8 19 triple_2_7_8_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_8_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 8] 23 168 168 [
    "P7xsSpHklcSl6ItVA0ENghMBNJhthegBreOVGUWZIYVZmjIsMjuhpMtKF0JmpjBFAoHh+EpTMKrPKEoGrgSEYLXCBCPS8BIoZBpQNGyJkgBxYFhVxEPmGJSmJzRapuqy5ir3pQArTiqIRRaFKFozWkqxIpEEgbxWgoq4WlpgeggolMhz105MnIFSVKKDZjxVN9WCS9ATTKCSDMqoZSCGqksw0iCCJHYSWB5cRekXtisIl4VtLEsYWmYlysLTiOQ0SdUFHKyxawgECHGCKVBG0pJr"]

def triple_2_7_8_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 7 :=
  sieveEntry 8 d 23
    (checked_triple 2 7 8 23 triple_2_7_8_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_9_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 9] 7 183 183 [
    "BAAIAAAAAAQAAABAAIAAABAAgAAAAAAgAAAFAAIAAADAAwAAACAAoAAAFAAgAAACAAoAAAAAAoAAAAAAQAAAAAAwAAA0AAAFAAAAAADAAoAAAFAAoAAAEAAoAAAGAAYAAAGAAwAAAGAAoAAAAAAwAAAFAAQAAADAAAAAABAAAAAAGAAAAAAEAAo"]

def triple_2_7_9_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 7 :=
  sieveEntry 9 d 7
    (checked_triple 2 7 9 7 triple_2_7_9_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_9_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 9] 11 189 189 [
    "4FUQZiSGYA2hAG2piFVlWoSCgeJeUCVKZUaU3gBaGETRaKgQiG0gAmVOCQ4MAKTgQhHqodCIgN2o1ESAAAVpAKoaiGUeTlJM1QkWUo2Y1YHGYOjUoNJR4VqJwNac3oHmTOEZHlWCKaglKKnmRQaKHBggkhDBgC5lXKCZyYDMzNDhxA5JAgqNgBopIqJqXKAcQE6c5pRJZGWhRGZYYAgFXOClzFJWFWDlpNZZIhDhyVXQkOHSRmnMGqgQWJCZ"]

def triple_2_7_9_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 7 :=
  sieveEntry 9 d 11
    (checked_triple 2 7 9 11 triple_2_7_9_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
