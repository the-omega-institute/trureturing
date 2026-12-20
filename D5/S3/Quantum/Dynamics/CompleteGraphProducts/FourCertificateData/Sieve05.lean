/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve05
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

private noncomputable def triple_2_3_13_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 13] 13 105 105 [
    "AAAAAAAAQAAAAAAAAcAAAAAAAAIAAAAAAAADAAAAAAAQAAAAAAAAAAAAAAAAAAAAAAAAAcBAAAAAAAwCAAAAAAAkAAAAAAAACAAAAAAAABAAAAAAAkAAAAAAAAKAAAAAAAgAAAAAAAAM"]

def triple_2_3_13_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 3 :=
  sieveEntry 13 d 13
    (checked_triple 2 3 13 13 triple_2_3_13_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_13_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 13] 17 117 117 [
    "wRyBZuwzEEhEg0SgjyQglASxcO3CcGNXTIWEnwlaKU5waDmRgKwDRMcoA4cEnmRsEkFxAdwwgtagCrBavkSBLvByMKwmaUSu3asgGhy8IlX7JQQg4xWLEMwQuXoZQAXASYP4g5WQCByaCBT4aFUAFCJX75QkVpMADTr1MljopWP0JxOAk7NUjBCtaujJJYHDRFG"]

def triple_2_3_13_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 3 :=
  sieveEntry 13 d 17
    (checked_triple 2 3 13 17 triple_2_3_13_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_13_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 13] 19 117 117 [
    "IZk4ktlKKHyQaokrG5daBTotCEyaVWmYxdUEFIJkAo5FaElQCCAXQUGF0hcgKYjFgRzRIWE1SYKhyrEjikjYUiFEWirA5IcqjjIILlgBlERTwIATEsgw1DpckjxBfunYlOroCtSMSQyiPljpKODjVYMDZpCKUpFhK06scyHoAAi4YBcmkzhGpILVWrTgkiGJzZY"]

def triple_2_3_13_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 3 :=
  sieveEntry 13 d 19
    (checked_triple 2 3 13 19 triple_2_3_13_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_13_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 13] 23 117 117 [
    "k2yuEJAQCCEkMgaTYT2MCY1YFL4o1GxgjtqtCgVJTK4gmJg0NDtXjQelFo6szij+KAqIZIvE1kmG7cSNxSdMgjS6VpwFMJbzXBSDiwsAAKQ9JjLlSooK2CKGDrENeVy8oABbtBEyRpMUoKt0CkCy4GsGZyWlQJ5oKEoSN1n5QkW2s2msSKWFMHjcOkQ7ZeHXRQS"]

def triple_2_3_13_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 3 :=
  sieveEntry 13 d 23
    (checked_triple 2 3 13 23 triple_2_3_13_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_13_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 13] 29 117 117 [
    "g1V4slpVbxszBR2PlKPPQLZxhiLf3GplBqrTAdjdiEiMlXn+tCGN5JYFjSAmkhuZUOaVUCtyhJYlIwwIFMW4gO2z9unGoV4FzNcY5gbSdGnq8WiHleVAwhdAvjTkDj4zmaTKbzrkRx6OzKRhvV7YibkmEOs8oBOSTDkVqibSPziUxoyBSGELK3gRO2zYhAI2jpH"]

def triple_2_3_13_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 3 :=
  sieveEntry 13 d 29
    (checked_triple 2 3 13 29 triple_2_3_13_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_13_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 13] 31 117 117 [
    "PtQsWJ4I9AOUGyPNvBS1eTCUY1N5scESjgcBDf6VoZ8ehHGmgAT0oTgME4JyL4dwsgQD2D5EEWGcMJYFbRnWVTkkJGZmZjCPXSo27Uq5ztAYE2YwbYEV9WgoSC0D0VtidO1rLku32E4goCWLDGwFdZglsq6Wzl1RNKt9GTIt666LPFPBvaN77uLotZvbk5i9DhX"]

def triple_2_3_13_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 3 :=
  sieveEntry 13 d 31
    (checked_triple 2 3 13 31 triple_2_3_13_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_14_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 14] 7 113 113 [
    "BAAAAAADAAAAAADAAAAAAFAAAAAACAAAAAADAAAAAAGAAAAAAGAAAAAAyAAAAAAoAAAAAAwAAAAAAQAAAAAAYAAAAAAgAAAAAAIAAAAAAQAAAAAAw"]

def triple_2_3_14_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 3 :=
  sieveEntry 14 d 7
    (checked_triple 2 3 14 7 triple_2_3_14_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_14_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 14] 13 126 126 [
    "pu1G0ixdapcdhGltZQqO3wmGpoyI8d8sVFXACfSwSiCyYCgMQeUCEgSgLPKC6kaMMwlCBlxNoAqVhojUMT4ZpRDtFpLz2Ubq0w5EwEkoKz6kXdhKMRYmKYSxLCRZYu2UyiTcJdRshchVMEraWpQQEVLjnqAHcJmSGjFT3t5o"]

def triple_2_3_14_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 3 :=
  sieveEntry 14 d 13
    (checked_triple 2 3 14 13 triple_2_3_14_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_14_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 14] 17 126 126 [
    "F0R5aARLpKtWx8aMADZaKASsKkXpNALxJBOpRQUapnyQQQHCCZkmAuIhTD0chUj8Iu3xRIhRCtcunAlSMYJUcjTZIUKRIUUBUZ9WDzaoOowwZQgGC6OIU6BYCmiBeBRD5MPYBlUp3iFOoELpcNxb5eIlLlWJEgdIGB8kGBUJpcmSo9WgUCdIQFL4AJi7sgvUb5QQ3JZYomZEGH34wK"]

def triple_2_3_14_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 3 :=
  sieveEntry 14 d 17
    (checked_triple 2 3 14 17 triple_2_3_14_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_14_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 14] 19 126 126 [
    "LT8wYmDiALwBRAWoRSqSjVjIhLm7MaCDq8gyQMicuY4JNM3YpOOERSUvV61Qi2KCKpXCZIy3JcaNIy8eEQAegRSYUINgEeClCD2eFgQpkxDp4cnyYZSmGEaclnA0QjgQkAQQ5VeC1YpImgB2apDQ6Ey0wwCBJipIjD5xOuiMOYrCDEdwwTdahmBAKFD4UUKlrYiuI6ZSnTbNEHg05U"]

def triple_2_3_14_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 3 :=
  sieveEntry 14 d 19
    (checked_triple 2 3 14 19 triple_2_3_14_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_15_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 15] 5 121 121 [
    "BAAAAAAIAAAAAAACAAAAAAQAAAAAAACAAAAAAgAAAAAAAEAAAAAAgAAAAAAAhAAAAAAAAAAAAAAYAAAAAAAAAAAAAAgAAAAAAABAAAAAAYAAAAAAAAAAAAAAQ"]

def triple_2_3_15_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 3 :=
  sieveEntry 15 d 5
    (checked_triple 2 3 15 5 triple_2_3_15_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_15_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 15] 7 133 133 [
    "ALFyzcQriooxeLLtRiWepQtcaaOSwSwdcSmZTQKYRlummUtFSdNG1LUYgJOVmr1hVUKIlYKyBLckDNozVbFTOoceLRbTI1xxhxgT1VqcsqaciLpurdKN0wytAJZIWJmVJcNu2"]

def triple_2_3_15_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 3 :=
  sieveEntry 15 d 7
    (checked_triple 2 3 15 7 triple_2_3_15_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_15_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 15] 11 135 135 [
    "5NydSRhFQeipTMCkAACEEERZnJgFYWAEiKkQQSCSSZ0oRMCh0k3UhaAh2pXZSoKJzpJkBlwcllJYiOhQUQRcDQhNFUFWHiXMpmAhCQqaxNIhnpIFQGiKIhTe6pGo0gDRFgxoVonWCeEREMVg3RYlQCJeEcmYQSXhjUhlGAYlmqZlVJEkFSDM"]

def triple_2_3_15_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 3 :=
  sieveEntry 15 d 11
    (checked_triple 2 3 15 11 triple_2_3_15_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_15_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 15] 17 135 135 [
    "jGA0GmGTZMK4LBYr1aEKrnR5EpRbgarQg8SDCLtAjURcSNiAkMplxALKzAwcQnC4MKiQZQmmBZgATgdeAIUlWFgrhIFUyhSnXqBcgj58KpR7dECCihAA0qgUuSxJIHmidGKVBOIhkwsMMRawAQx7pYE2odCN0JcApVb5MQGgJQPTiJKs3bQCO2JkYg0A9goTbFgrAsQGC36MYkVgJcsBEUclghcEhCE+a"]

def triple_2_3_15_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 3 :=
  sieveEntry 15 d 17
    (checked_triple 2 3 15 17 triple_2_3_15_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_15_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 15] 23 135 135 [
    "VKRAMrH8JfAhUAIA1wGisHM1AnBVEKOArKA2W1AQVxY2qAQBZlCm9EBV5oUqJZpZBjzMMrUrKJDUFDJFnnsFdOZlpWWkboQNC0oSwxbmYRS6ZOLorYeTwKAdQFEMVi0IOsPrCgeF3bEjTHpSj15xREDCy1GlycSiTH64Yt6ZVrxIEwSx408qmQ9oAnAt1GyqLeOyCY9emBIRFxK16Grj5pIiTcUPEKy8g"]

def triple_2_3_15_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 3 :=
  sieveEntry 15 d 23
    (checked_triple 2 3 15 23 triple_2_3_15_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_16_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 16] 5 144 144 [
    "SIUIMSkCcaCYQMSMCSJcAcCTaDkkBCRBRJKZZaYAkhRbYMMESAYBEkAiKgLScQciKRkhiITaKYKYaJSBZJkIbRkZMQaCgjYjbihJBcLBLMEEgkTQLbCkTQLJUEaTgjESjSERiIEjUibacQhM"]

def triple_2_3_16_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 3 :=
  sieveEntry 16 d 5
    (checked_triple 2 3 16 5 triple_2_3_16_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_16_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 16] 7 144 144 [
    "TYNYm2OqQuxYxpQsmp1m2R0SpQ0BMMQowgeUM0QYUpY0lEeUgDybcxNYwJlbNE2OTohdz2QkaIsIySqjlS0whBDYCZpiurmyFJZCyKbtySj0JxmDIirAGjwCqhJDZxCAUrI0lOUwyIrRikwt"]

def triple_2_3_16_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 3 :=
  sieveEntry 16 d 7
    (checked_triple 2 3 16 7 triple_2_3_16_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_16_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 16] 19 144 144 [
    "yTiBAHDJceJkDEGNBqJbynUJKpgkRQnEoUOtyjZaHBaQcg3AFZFw6AkiFI8MBGKAFmoEKDF0g0KRXJGVghCWMDnZdSpVJgiMBZRgx3iIjQCBNWNEKBJIQCqKjSwBAlzKWQhhCEWk4gBapCYdIwosogAwAxiMgCKVjTYFYx2xZaHwAGOxC7UYICBaSnVAuIEHA5IJBQGjrTA4EChxoQm2gIPB2QRatiKyaJY8hIj3rsiPQZ5O"]

def triple_2_3_16_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 3 :=
  sieveEntry 16 d 19
    (checked_triple 2 3 16 19 triple_2_3_16_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_17_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 17] 5 153 153 [
    "IZSkTMAIIERcCkbghCakZiIgkZZQLcgCakZATLUJjJLEMKKAjYiajQYhMQEMLjSjEACMhDLUiCkEMbMRiRDADjiIiJIECaLJgLYkgQbRCTaRQMkSiKAAiIKccBSkTcJCKhShUaJbkLMCKETbQLIakjYbY"]

def triple_2_3_17_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 3 :=
  sieveEntry 17 d 5
    (checked_triple 2 3 17 5 triple_2_3_17_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_17_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 17] 17 137 137 [
    "HAAAAAAAAAAAAAAAAAAAAAAAAAAAIAAAAAAAAAAAAAgBAAAAAAAAAAAAwAAAAAAAAAAAAAgAAAAAAAAAAAAAAKAAAAAAAAAAAAAUAAAAAAAAAAAAAwIAAAAAAAAAAAAA0AAAAAAAAAAAAAoBAAAAAAAAAAAAABAAAAAAAAAAAAgAAAAAAAAAAAAAAQAAAAAAAAAAAAAMAAAAAAAAAAAAAQAAAAAAAAAAAAAYB"]

def triple_2_3_17_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 3 :=
  sieveEntry 17 d 17
    (checked_triple 2 3 17 17 triple_2_3_17_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_3_17_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 3, 17] 19 153 153 [
    "JEcxQq3BFHKS5FTsHkkWBSQ6kQiqpOsjoFFnB6BRviI8elmLAIlGLCPKCLCJK2Dwcm3QcMFxJCaPkhEgKWixaLBjYQIDLFOHR80ANkQ4SJBJeaPlAgGuBBFQiB0RUsgTMMQ3QiKDSTuSICLFXtXRlYogq9WS154GkEjpMDjROKIQgElwVcgYKDsZKIITyKDThNWgi5xgiR71MIir1awIZEGiBgkiHZBKdklRBNCZYpKtjBQchHihiv0TiWsorlY"]

def triple_2_3_17_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 3 :=
  sieveEntry 17 d 19
    (checked_triple 2 3 17 19 triple_2_3_17_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_4_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 4] 7 48 48 [
    "VEKcDMagIokSEWIdGFKD2deqdGrOrqBjbojwZtCxo0UekRUO"]

def triple_2_4_4_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 4 d 7
    (checked_triple 2 4 4 7 triple_2_4_4_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_4_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 4] 13 48 48 [
    "apRwyGoebmrITILIWyaoHg2wzEzpVe4N3Y7KJlJR5UsKIr2amVFVAjkwGe7gkM5U"]

def triple_2_4_4_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 4 d 13
    (checked_triple 2 4 4 13 triple_2_4_4_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_4_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 4] 17 48 48 [
    "OzaIgngAdYGwYMWGBEUSLSDsQkmLBHMWxVWlBShOnCb1Ej3gAGGkxdID2y8ethqIeHCKJaKX5YGmTj1K"]

def triple_2_4_4_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 4 d 17
    (checked_triple 2 4 4 17 triple_2_4_4_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_5_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 5] 13 60 60 [
    "BhpyaYKaTE0QDFkC3aqNAGqyKiniILpccBmILK6lcpoJ2Gmt5lDa7qxYWlMOqpzEqN5siZDgBAKzRy4I"]

def triple_2_4_5_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 5 d 13
    (checked_triple 2 4 5 13 triple_2_4_5_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_5_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 5] 17 60 60 [
    "LGUsIklBMMsnyhctWhdAPThtgDYjYgrHEBDlWaxWIiidWAoRAfNloxSJWBEQKSy9UPDL5YLFbNOknT9GjSKxIN4oNWsGbVGgkDmC"]

def triple_2_4_5_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 5 d 17
    (checked_triple 2 4 5 17 triple_2_4_5_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_5_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 5] 19 60 60 [
    "hAxBBwDJxESIAFSxkIBLDXgAHgBL9GxB7IcBUbZULkBpYiRwIPy4SZAmyKoWAxKZWDiAChkyScCFWS0emDCIgszqsKjB85aSUCqM"]

def triple_2_4_5_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 5 d 19
    (checked_triple 2 4 5 19 triple_2_4_5_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_6_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 6] 11 71 71 [
    "Ad3lnOxZwlFaQCnJAJ0QjMVJzQHZFZSqXGiqniYghJSB4JmEDiIhSloCTaQdaUGoHoQAECFN1hDdWZHWHaDJSK3VoqDciiK"]

def triple_2_4_6_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 6 d 11
    (checked_triple 2 4 6 11 triple_2_4_6_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_6_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 6] 13 71 71 [
    "Jq4OQasNomlCDRqOLxBNotJmFCmw8GXl5k7xMzyUJFUElaZmqp0BYIxBwpcxsV4crdqW3GFY3sJIUBBZEdgYEgBJrtmRoKC"]

def triple_2_4_6_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 6 d 13
    (checked_triple 2 4 6 13 triple_2_4_6_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_6_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 6] 17 72 72 [
    "jzDCAJlQNgNlgkWCHCCdKlQQQhQypEq25AOwkDAZNQKseOHpoAvmahauXJpQsBRAAQXztEtBp9IGjqRUFlrkAI4TBWJkhEeN4gMImTAqElx4VQBBb0Eqghwa"]

def triple_2_4_6_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 6 d 17
    (checked_triple 2 4 6 17 triple_2_4_6_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_6_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 6] 19 72 72 [
    "HwosKMYCgOP5KSSgkMGUHQZscwFEUew3BBHEWIUQSBByeEBK8AgT4cUmnscQGQLBTOTAMKSBZEAKhjhcF2QgMtTMCOw2QYkBTTOQMBilUljzlQATyYcQh6Ye"]

def triple_2_4_6_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 6 d 19
    (checked_triple 2 4 6 19 triple_2_4_6_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_6_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 6] 23 72 72 [
    "AR1hGgyIqcDXLQWwhLVaILK0iD3rCmpKikqFlyEVhirmqVaTekBmxWJqXtQVhJReigWkNkRVZZAjCZNHzU5UOTnpMf23oeoo4oBbOibJCS6YWCrIlFqSSI1k"]

def triple_2_4_6_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 6 d 23
    (checked_triple 2 4 6 23 triple_2_4_6_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_7_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 7] 7 78 78 [
    "DAAQAAAFAAYAAAEAAIAAAAAAYAAAAAAAAAABAAwCAAYAAAGAAAAAAAAAgAAADAAgAAABAAwAAADAAg"]

def triple_2_4_7_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 7 d 7
    (checked_triple 2 4 7 7 triple_2_4_7_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_7_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 7] 11 84 84 [
    "TgoClO5oiC6JGWBlCaXIEhnKVSnmgFSmmqCGBeqqUa5AoKypjiSoIhENWamAhUUJnoZijRWAiCVaFqUOyAXdQlSehl1kjYWEpWYQkOiYkdaZXeZS"]

def triple_2_4_7_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 7 d 11
    (checked_triple 2 4 7 11 triple_2_4_7_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_7_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 7] 13 84 84 [
    "8g0SMyYS0QnIiu6NoiwSbSEtXQsJKHKAJa4tWOzVgK4sWqgW1KsI6yhezpFViKKW1lwY0IFzRERaKMSYJWLY8lLFRgGcrZnVKznw5UHSUwHzYcGO"]

def triple_2_4_7_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 7 d 13
    (checked_triple 2 4 7 13 triple_2_4_7_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_7_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 7] 17 84 84 [
    "O3roUoA4BYJUy8EA4a8OkDTQaNnocGiDJ8WoB5hYuFMdMFGcgWtwThGC1hBYwzhdWhBgVMHD54chHgAUwwCwUrWYFUHywUQH4j0Krmo5QPCUNeBGqogJAEEWpDB5UwjCAWpSZVGoDYZc"]

def triple_2_4_7_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 7 d 17
    (checked_triple 2 4 7 17 triple_2_4_7_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_7_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 7] 19 84 84 [
    "CkjgQAlUSWMxzQgI5QWESAAoElSk8GtEi0Wtmg1UlDopCJWwICuEhJdMIgFVOwpBERQQaCwhaNGApQsguHoxSJkMoUGXCsYoGq0CP0zIUjASgIgHaUUvlIASQhkhYOlxFcMgZAkBQSBT"]

def triple_2_4_7_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 7 d 19
    (checked_triple 2 4 7 19 triple_2_4_7_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 11 96 96 [
    "BBqelgUGJIHqVFZCCSXgDJJcEgCpjRSaldgooNTqnqyQoZHpFCCh5QQCRIWZFmBS6AigxZDlEcogRJpNgAxURdpRCGxhgFYAQBGpZMFg2gSpkUVloU3hJmQAVp4gzF1l"]

def triple_2_4_8_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 11
    (checked_triple 2 4 8 11 triple_2_4_8_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 13 96 96 [
    "EswCVqFejeXNycUCKxaBrokyblSxmqqRgQCPao6pFo0A2iTmITKfcRhM6oga2WyMGQABDajynxMc0dVM8y0xBpTo0gicShSV8RRYMfGlVGGDLMchGQGX6tGXYhAqaQcV"]

def triple_2_4_8_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 13
    (checked_triple 2 4 8 13 triple_2_4_8_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 19 96 96 [
    "E1pZEkEUxYFgRRMuwQlAGZC8MBIaJfQG4FEFZURkSVLESPZZgeHE8NMHiYAdq4SIGnoRNCp4JpAnAJGaMZhdergR6cJwR6KhBSREm3CAVSZ8tENYB8AA561OMIMkkMB8BBkXE5OkAUESlwCMMHH0hSlgp4AmUMkG"]

def triple_2_4_8_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 19
    (checked_triple 2 4 8 19 triple_2_4_8_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 23 96 96 [
    "rmlcaNW5JEuhZBFNh6VjMJcZM1wo+Qg54cMxBBWdkkZAYHIINm0X4Nli5c+co1CWoi2b1eG3ZGdMQtheCq4loUbDOny4KAbhRVVVmj74UuSIdg2abWmgmoWUNmrJqlWxpaGL79OtIZSmNq8dGHKxUIUISMgRQoMJ"]

def triple_2_4_8_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 23
    (checked_triple 2 4 8 23 triple_2_4_8_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 29 96 96 [
    "EzikFoH0KSpHjmj03gXDUMMcsnyFawMI5ofGZwOayEIvlGOoim6MaykbVDwv3hKsKMNJmMWKlCHwYFJL24piyNu2lXLeRWBDm62ypZMuyzdyEAvnlgOa+QOTbg+yEHdCPLqAOcdNj70IT4SEos62o0y5cWbVDJTZ"]

def triple_2_4_8_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 29
    (checked_triple 2 4 8 29 triple_2_4_8_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 31 96 96 [
    "KKgzJEh5erMBvdRZAUcnInGbceKVvnHJs86GiZWF4tLilJdwto78gJ8qMMKuBP9CG52bpcGjaZgy3O2hMLwYu39ECpntpc4M2aBgE/CqztNf55e5l3emNUYf0EWPwXJX2G9YeP4KYFWg1AauBhMSpxcuWxvWk4Eu"]

def triple_2_4_8_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 31
    (checked_triple 2 4 8 31 triple_2_4_8_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_8_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 8] 37 96 96 [
    "SkWOCBJcShXCgUPMChAfhakKdefDILBcTXWQFSITkggiKAhGSUTHFCZjUAFbKCAORddcgbNVWUTBbPSkNkjPKCISfMjSTfSaCCeJhjTSBIchKiHNjMXeASDQWBDWZBOAWACcaYcJgZJEcBAeidDAahSNcSHYdYNFUbjAggTEUCHkYFJIMTBLgkhcDfBcJDcY"]

def triple_2_4_8_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 8 d 37
    (checked_triple 2 4 8 37 triple_2_4_8_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_9_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 9] 11 108 108 [
    "IVaJKGjWnOAaICnlUNTpiRliEcZGEEJIlgYKRqlWZdgS5oqRqmBmAFIITI6IDdzQnBIoRaSU3EScillEoUgpXIRcnEkGQEVUkqqeFeHFjUZIDkDUzNVgYRYQQJ5RxVEk1UYRUKElCCHYVgaN"]

def triple_2_4_9_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 9 d 11
    (checked_triple 2 4 9 11 triple_2_4_9_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_9_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 9] 13 108 108 [
    "JO8eIY2IHkhgBwHk1pyogZjRCPZyng3qyB4EnR7UrgXURG3RhSZwEFhd6dXy6uHuJUzlbxxYpeCxKExlMgbqxNDaKjbRqmFHcVwoHmMIlqLppsDpgSFzTYlpgukQUtJxGKUBYETGCQ1IBdWp"]

def triple_2_4_9_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 9 d 13
    (checked_triple 2 4 9 13 triple_2_4_9_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_9_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 9] 17 108 108 [
    "kGyYWNXK4UJUKdMFTINWsjC4QwF0NKpTrdeI1IgWvDqNOMYRhUthIhGMRINOj1gEOJig1SpAwBBHHKNAIhAtCCI8oKKUoUYID8ZcwAEOKICIREpHrBdtl7IWQDUAfgFi4chVKAMwjINAuTgEIt2TZMu3K1QpTQ0KmDEIKFVjcANIsNQwUqwM"]

def triple_2_4_9_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 9 d 17
    (checked_triple 2 4 9 17 triple_2_4_9_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_9_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 9] 19 108 108 [
    "DWJ9gymRJYSniFIC0YoEoQgwcnE7ILyicIWQWwETFiLuUBIBxABErJSBzaZSAzoIEKGEVUowgJOBn7YCKU0simwZQEOXKgMC2R+cCl0FXDG79QnBLFNCoacEHh7RGpCA8cFYQxMOiMJZkkCEbQ3IwQA4RAFOYSIZC1DOQJGzATuXASCwkBFl"]

def triple_2_4_9_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 9 d 19
    (checked_triple 2 4 9 19 triple_2_4_9_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 7 120 120 [
    "eV2EwLbbNBFU0cDpJTUTT10dSyIOiKZr1VaItpeiWGegQudDi22yeIxmtlmNLcSGQpJJsFRQzMhAryT2oGwLgdpoFGSx1ZZVjmcGERMqprGgVqkmUYjsJpsZ"]

def triple_2_4_10_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 7
    (checked_triple 2 4 10 7 triple_2_4_10_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 13 120 120 [
    "ho8VwUgInkpJJa7MVqIc4BKEaWSdIaUWENAxgMjE1gxIVZDS1gjp0N4u6m5qQMxwzcsJ1epwBpgkjigycaCPwNQmciYkoqptRYrxCF0tjY6AVExMgtql1u7KLGLdXFqlWk0JamxtpOlwqdCSQBmyUMCf2iALFmAe"]

def triple_2_4_10_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 13
    (checked_triple 2 4 10 13 triple_2_4_10_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 17 120 120 [
    "Ij7sQnCC+CrRIVcq2yAIvRDNcpXBhCGDQMWq3TZCOCRpKBioNOkyoUMBnBqaqhbwOOBJ0ErW4AGOY4gQhmQxajQQkOqSj0Oo1a1CiiZwCjTQQes1DeMOk7xerm71UHgwpWrSSIAEH51AACI1cwTYIGmgZdMowy5epCqgSpyohEGzxoYmGhROiGrtEHECSKMj4JKtxYIQ"]

def triple_2_4_10_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 17
    (checked_triple 2 4 10 17 triple_2_4_10_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 19 120 120 [
    "JFSIPN3xQkJTUOcyiDECOYEUYmmMWMiASJhkADARGiYFgKzTgEuyr5OHjIIEF1b1UAVKKaJJMQSB1idOQDoQgSUByesBwdCEQTFHC54JKMV5sEhDR0UiELSSOYKASKYq1UtiidSxTBoODQAYEQksYeHHAOCJI0UWsDwMGOUQhWumcoQp0ypMlTUFXq3Z1ENEgZSRwwFQ"]

def triple_2_4_10_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 19
    (checked_triple 2 4 10 19 triple_2_4_10_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 23 120 120 [
    "RBNIlLEbkMLoTlOhlQJeNGFUcUJVNZAKqgsSTxVdArFgCFyhyMPX0EdKp1NkFWiIZHpY5Kv56EnPEIQCVJ71CWLN9Qr6T0ciUiUmtppqUhjNWWBncUS1AViYxJytMwkdVkuCKIXDCCIYgo1aiJ1D4iPHiOIxgVxMgh7pCBidSnsq14AzaTAoKpFUWMW7QmmAxWg2zpmE"]

def triple_2_4_10_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 23
    (checked_triple 2 4 10 23 triple_2_4_10_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 29 120 120 [
    "wJ7QDAlpmYGbJoVmNVUXRzRGmkUSFLTCkR1GRy4wRpa2GyEYpWT9hZlOhlMaXsBJU1tzcYUuJdYEMYeNQzDNBvZYhT3WZlgW0gLRba5J3gUEuKR3cbSRC7oRi2bNuuaoCGGgIviGskptgl2x4Mk2e2Las1UuGhpx2FD8gTpBdJtESVODeqmL4cmUAniLFVDELpqyc7Rz"]

def triple_2_4_10_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 29
    (checked_triple 2 4 10 29 triple_2_4_10_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 31 120 120 [
    "VTGqSAEOFfwRYsWPGKiRg9NgN9EwyJY2VGLo0qemkeaGwo34m6BCWs1HcJ23eBQberURfRrQPXPP9+mvVAchWpa1u1XCAQnuW3Jk1JzvagnrxD+cPnShDmca2Bkvc9XBBMZuESFQwoKzt8lcRmqtGYJcahH2OjGUvJMMMXN3HHalgxhIp9GjDXmvVrShKkkOAUN4UA7t"]

def triple_2_4_10_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 31
    (checked_triple 2 4 10 31 triple_2_4_10_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 37 120 120 [
    "BiFdVSgPhScJBkWbCbeFadeHdhAbbhfkkHIjPGBcbNgLVVCMIECIJhQbWWNHMIGDWTSdZUOhBIIHIOPUfEbKJfPCBEHIXhfGEGKLVibREFAaGYigcDRjKDaLkGbQgBKHIBSTjCeUhUObScfSGKUikKLDZUfNLhCbLSZCWYEYJQdJVMBgbSHPgQGOIbKAIbMEERYieeDYSVTHGiCiYWMcjFUgIAVYIUFKjQAYiZUVXRKBgRYN"]

def triple_2_4_10_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 37
    (checked_triple 2 4 10 37 triple_2_4_10_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 41 120 120 [
    "oQmWkTRDcNDDnCDhBfhBlGomeQfJPNVaDYhBJiIGALHjWZFfaGNKRoLaZKeFOEeGehUDFDTOUZAIcGOQODVJBUEKlWHHRWPlBFOkfQViKkBJSfdeEleCKOLDDJGmKDHjaPjjEljQnUQnMGOABPiLWEcSMeiPccKiOXDAiMUbViAPniXMiGOlcigcgHnFOJXBfLMHnPeeMZYOOUGgUUFGQaCEegEaFhKYkXUQgFGanCaokiPT"]

def triple_2_4_10_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 41
    (checked_triple 2 4 10 41 triple_2_4_10_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 43 120 120 [
    "plEnDgBijLUDDYMpgenGniYlqcOkXEmnnhJceAoaWPOLqHoCnmiAqBUAmhiOdeEXkncZeYAMDSmdZLlULIKjfpLUVPTOMkHaWGbfPMChIVAGFTWUmIXJUFDFFMjIlWpSQVDllmTEWaIfQqWchfLHdiQnQbXjohMCQGhPFGGAjHZUDVfZFhSqFXljYpfWgBmjSOQGUPHjLchmVNCeQhiNghpnJCLLOlqFnLAoTMghYnKRhTUT"]

def triple_2_4_10_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 43
    (checked_triple 2 4 10 43 triple_2_4_10_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 47 120 120 [
    "hOpsPnjYRYAfBuDsJFDmaUaPSdQiRXSkXhDHOnaQlaTMXpOUjtpuKnjOVTJaeLPqlpRdAkBgkOPFuXWRZZfZChTYKRAPJFPaQoAAWBaGhrdXqaSPmFaBeFUWdTMGRQYuNuAgtCpGdlpSEtTdtVQYnuLnrhqcVdJmkOAItBQCGCQIbEUPeXXuZUmpYjfiFtBXaVLHXiAJEBFrNnuTlpSfKaqjWgUWkXisHCJMaimQcViXgVlk"]

def triple_2_4_10_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 47
    (checked_triple 2 4 10 47 triple_2_4_10_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_10_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 10] 53 120 120 [
    "zpUvLWFBTSsIkEkMaAOHZOcFWXRa0fvFJhQHQfsYVqEdAPYrXKiGzmUjuetLwhGhRbBJk0BkFFgxJflOxTzLjHxiDtcgFsYLTpdHqnxwtpLMDhntWOkKTaIuFYNMfJrzPRSlitidBAZnLUXOSZ0ygZwLRmwzTkSVtpAZAYjHLrcfNJLgVSHvi0ZgyFqTtHTHwsXO0wdwMmipWXhEclZdutYfkgUQgHCdEGVvZKHEqujwRoxe"]

def triple_2_4_10_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 4 :=
  sieveEntry 10 d 53
    (checked_triple 2 4 10 53 triple_2_4_10_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_11_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 11] 7 132 132 [
    "0hWpji0KWd0kxVZeyTokpFeTw2TyGDtiZthMlJBmjGAWUWiMCTAzqauFYgyjiruziQQ1alxzWraMWcBRR0CGkerdGgOOuZYSpcowOYEcO0ayWrkIxgicrRCxcBQomquKMiuw"]

def triple_2_4_11_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 11 d 7
    (checked_triple 2 4 11 7 triple_2_4_11_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_11_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 11] 11 122 122 [
    "EAAAAAAUAAAAAAQBAAAAAADAAAAAAcAAAAAAACAAAAAAEAAAAAAYAAAAAAQCAAAAAAAAAAAAAoAAAAAAwRAAAAAAQAAAAAAAHAAAAAAcAAAAAAgCAAAAAAGAAAAAAEAAAAAAQBAAAAAAAAAAAAAcAAAAAAgBAAAAAAC"]

def triple_2_4_11_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 11 d 11
    (checked_triple 2 4 11 11 triple_2_4_11_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_11_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 11] 13 132 132 [
    "gJDaquHjhNjtiRVALKDFHpwsILkGCCAiIVGjZMHCVNCjkdJEJvjgRAkG7O6iVUUI5tWyJBMlVCHmhJgonEzdECGJRknGmRsobcXQZUzK5OJp3o3YrIWwgqHHcRlAXlLy0gZU4BEb1OBvWCjZnpSa6WhtEg8oZRyiIBTKmyAjDb1MbC6y"]

def triple_2_4_11_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 11 d 13
    (checked_triple 2 4 11 13 triple_2_4_11_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_11_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 11] 17 132 132 [
    "pm5AEmGIUWMEaJACEDlIFAYQQqWbNevVhJKDkKxavjS4YlRqhIuEoVEvlS1KK3I9MP3AuSFGkoYjGU1IplAaaqAihULXzBcsB5QcFobccvlJdIAUZAaFE4dYqQg1AtgK4QADYIAOSR4MJWIUIwxpsYwyKBOGBoBDNBCgCPFYwIvCzBUFk5UgQRLlIKETRgIABtKiyqIIKnQBUrzr8Umk6UUhhjUe"]

def triple_2_4_11_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 11 d 17
    (checked_triple 2 4 11 17 triple_2_4_11_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_11_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 11] 19 132 132 [
    "SmQMWBUQMOKCcgAySRUaLAbEQBQ5JIFQ5IKLjh1MKjrNCPTTsCMRxBWFnzJWFCs0eO0R9QRBQJbkYTCNiBkNCSBAQimjChWJ4zhkqX8FTnSk1GD371gxR81KylpNAiU61Eol40StFU2cNETUCE5YxYki79cBFzoaBpqFkBEEKIhWSqOPkLFeOUo4YLBUAKnjIZKI0p8aqk79Illg9UORQEKmToNQ"]

def triple_2_4_11_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 11 d 19
    (checked_triple 2 4 11 19 triple_2_4_11_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 11 144 144 [
    "iJhSwlpoxUIWBFYlIMSJWMhkKFWg5F2NygWUFJpWzFSgGKIWGowkJAGW1JnZahEYpFEK2lJJiFZKaSzY0BDqJemGWWSKAIXgoepMAS0JZFmF5kWQZiTJ6ImipAAKpYnGmkpeEUZK4ASaHenKCKKVXeKOhA6cDREakWhiZgHClpjGWAQVpA0ZxJoVYMaoAoSd"]

def triple_2_4_12_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 11
    (checked_triple 2 4 12 11 triple_2_4_12_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 19 144 144 [
    "CExlESGB8gEGq0Es3LYOGIgsauHUUiQJxJeGDjYORw5pCM4SQkpQyccGzREkOwoQejkIFFFmpcaglSYcuVrscQoMYkCHJGPAYBuGk1oFMnhhVERYyZCxywBQwxSFeC3CgML3IxeOEKeKS2gJJuY6ZgpVM9kmTU4EAE4dGmAKVavCKGBvjBEYEnjxkgnaEQSzCGTjWrpGRJA6GSAUIYw05dORoyQgRCakgGEsdkhVhBThDiBe"]

def triple_2_4_12_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 19
    (checked_triple 2 4 12 19 triple_2_4_12_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 23 144 144 [
    "SqtBNJ3hMRQwEQXJESGASQrYXDJxNWqDNJZxS65ECBpwOPSBUBVGSBdI2jmeAmgVDgqhxOoitwm1BSFJDAxKkr6M5kvF6we22QaIUEVdQUxpgANQiEmtZpGcLjg6WFZ6hOOACYClzRVBHW4cAEgSoeokt0cr0SVTt6DEqriJ0IhiqYCLjiwGNziJMlhkCDFmjiIOWzkUh5SVhGbiFcRThJBiwjVZtZTimNLKNBFwpuEFRKsg"]

def triple_2_4_12_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 23
    (checked_triple 2 4 12 23 triple_2_4_12_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 29 144 144 [
    "gwjvGC4MnF3xWkVyV0+EVQxKp7dLMelwVFialpQ3K8qqMuz7uDBL+SXx7D2Mj7UcnYl1dCy7jGeU+ZpXA0VGPC1JbAASClg4p8GjhBvGAcQy6sJ0tRtonxFZhNXcuZNFhysLJjS2D2xzwcUeM5tzpouHN4CPDdVPH1TCvw9kBhlYbspuARLH3rjb0SMLugBBDNNxEXvdhjmnxUBFvsJDJFcZqOelu2j4APgSalq8ANl5j2au"]

def triple_2_4_12_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 29
    (checked_triple 2 4 12 29 triple_2_4_12_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 31 144 144 [
    "wo914rd4hIlDPxhn4xSbMv9JmnhbCLdtPu0H40KpcKf9erjXbSmaTUX+Ja7Hsdljxq0hzckwSYWuSeYrhZMnbgE/Ge8OPZY8gWgazGEKr3J/yr711K2rOdsGAuMUMJUP8u1opZ8ReUaLl9dYKElX3Lvm7+qEvmDCTe4Ub45uxkmtg4EE4K6ozzIvNjCzA0MGLqjutPcDzTuNRZkbz6NWS4r82RcYm09aLETkELCFh6FqQ1pc"]

def triple_2_4_12_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 31
    (checked_triple 2 4 12 31 triple_2_4_12_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 37 144 144 [
    "QePRHRZWVSPDEcSZBXUQjMJLVZDSieDDMNHCLGSKJiWbBTPJjGVdJBGJBkFfSkUYTcOVJTLADGdRDafdccjKfDFUDghhRYCeKKhAbWJERbCKZfIPPahTEPDjkdOTHFDRfXSIFJSjdFKiEiUCGOHDXDYegBHfdSBYjciFENTPFPIHPUFRDNAVkYDcIjdLhGEZHIeQWJXTYaJiLcBTCUASEKYkCiIEbIZBIRdXdXdQPIYIEISJSCJKYWDVEcRDLMOJDdMGCIADTEeJPQRKDHchQOcBEQgUjUbk"]

def triple_2_4_12_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 37
    (checked_triple 2 4 12 37 triple_2_4_12_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 41 144 144 [
    "CAckfBhZkUbWWPMDMeaTHTGKNQbalEZZXMMaaZADMjFIGAhlELKgiaPIHlIndJifeLjEMfjRDZBDIKIImZNYoCGiEbRImEdNJPGkndlHmUFbGZeGhRFliiMSOTVSmPFNVPBmAKQIcNLlEGJimAaKUnQgKBcmmLRjRWeDbDdVHJnJHdXOPTgYYNiXbPBJnjGJAUOkAWEfMHjShAWdOAlLBXbGjJVNfTRUXVVHTSlkRGCnTVcoceKdKniJCFTEmSBFgZdnceDZiLKgWNSOKNUWAkhlbOPCnmQY"]

def triple_2_4_12_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 41
    (checked_triple 2 4 12 41 triple_2_4_12_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 43 144 144 [
    "WmhGgVdoliMVcjncmbMcnWclFNMVjHInUQXpOinZYNSfhdkBUpSHKEBUCcPMGendDGhYOTXFHolaWEZnBIlACMeZDoAVWEHGAAjpOBikCmLiCSUBnFqXQgQmpopSgjOHjQmJbgckalUbiZhkAKUfWBcGMSTBeQIeKgTeIqeMflQURfoUbEjGgHYKJMkMngbKTfgAUgmKNWTBLgGLkRPlnNMXqqkILQipbWOUUWehBZTOeiHDlWTOpCKLioLjaXSOcNqlaJZRBXBibEkSEjYRIbdZeDhIaJFZ"]

def triple_2_4_12_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 43
    (checked_triple 2 4 12 43 triple_2_4_12_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 47 144 144 [
    "efHupohihbLukUOnGtcSeHroPSefVhtMnOmQgfkNhnrcSEMchVCumejQDRCquYImVZAjnnThrEoDPjdYPofNMWtoRuRIGSSsFfXHgSNiJMOurcusDZtFpipKMGLZFfSjCmXtCGNmoNonCauXjghCMOcacoZCWHTQjEmLihIOmcGkdJNcZFVTbuNGUcAZKBTVbStMLcKcLuBldrSDquBNplIQNRVZLdaCOuiGUWuDgdDLYhngAGCVqGgoVgQWEnlQPYpNFJCSpsSLVImGucMBusRcbRbEuiYM"]

def triple_2_4_12_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 47
    (checked_triple 2 4 12 47 triple_2_4_12_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 53 144 144 [
    "dekuRnBMqOXQyMuulwHUee0MJKoQRpFfseLEFOwsJgCAQYUqryJqcPsleGllGmaikDLfGLGiiHhWMziHBDeWJuEXQeZBealTmohWCcACv0WXhdMXMkkvoaYdQNnguHspbRXysezXniQzpQoJxuiOTczdWZHVGdOOgKnNuuCdZTpxEbnxJrtiCemuQUNEPAFOt0thzeGhLYmFiCJgGdjoySffJYzuIYrveFWQfT0nrFtJeyMyMqsPJpFOesMMBqtmhQzBVDcVtUHleXfGNSPcfmBPHktBGthW"]

def triple_2_4_12_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 53
    (checked_triple 2 4 12 53 triple_2_4_12_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 59 144 144 [
    "cPUrxo61YIMCvTmtfMBfYcdCdyIUy3ybPU1scRDydVutqqPnNrgiBJIgQNy63jFIoj2uXhHqY0cN4BeUwNEZSanvWMQZS3DQzgXWxCTq6n3fQQDYtIQW1dNIEVuM2VamSQj1Uikk4g13140QEdTgUmCMLrj3YVqc4j54LDB3HRWY6ZWdzuXWzITPNZSl6grMS6LJQmWyAyIMHNoXixaB5ctjKmBVUSxdiCD6to35YZME2KgadquwpLZGwalIMaFYEcts4MQM5Tk1gTuoyzMDxqppfrDCDfhz"]

def triple_2_4_12_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 59
    (checked_triple 2 4 12 59 triple_2_4_12_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 61 144 144 [
    "NR54e8Ak4cO8AtL5HfVPY1Uz0s1FVkuBjCfWRMrHk2jMn3eDzH57hVL2sfz3ePUHwasJaF3lH64KiJArH1sPIaf7Za4FVquUZOYWS5SgBac7ix4lnSqmbdxGICyrK6CNkOwMs3kwWTq6PaXykbIKBCAyKFhCAgnIv8TfNQVUbbgKV2elLGEVbo1Cx0QlP4rBJphVJVvjBwpllg33cdYmaA5FH6OQnQHUD4bIfQLSlv3UwsprL0qXuQBZFBiNbAI8hKVngqdv58kJ4g8Yr2l3nDrlyVogXwTk"]

def triple_2_4_12_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 61
    (checked_triple 2 4 12 61 triple_2_4_12_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 67 144 144 [
    "5m5oCGUWugoUJL9UZCzDLBAMCkBEcECokrUCDK60PEI4hjzGT90AUDBIBAuRBNFBFBYjJgkUMbyMPXM4pStNtExjGhXwgQJlARdqwjEsOQMYzFoB+q4ZEuTpQ1antckoExVDVHo5j2iDYw0SDQffaorSjfLeZRREghYBM1FRVAdKzEbXqMjHvLMkpbSpLBBAcwtZzEuYVDNwcJSVPPIeRImBOp+8SxpI1+sSVAeKW07QtP3wNAjGTu0o40Af3CWKEteeSILgJdaAlRoiTC8I0SvI4M5D1mgu4IITtA8K9yGrV/kE6xMg3utw2ISS2Y6yGBcUgzXmRRaNqhFZ"]

def triple_2_4_12_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 67
    (checked_triple 2 4 12 67 triple_2_4_12_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 71 144 144 [
    "n6MZFjdvCcgDFCGEJEzCDhMu6jLPem5joDAVoQoknRECa7FEjzegxjsCx6V5xJV4slQFCJZqtI3nPCD6Yksfm6pBWDYd25aFRjXyhjFpfFT4SFEF6Q1I1GAyM2riMVZaQUojemwVAWNQPYYjwmec0kZ1jaogEKYKMNkZj2kPBbEC3LMwKm7xnf7Go4SsdFEgLhsFEF24lQY22MajAcnkY7CGcj047DhJmMKISFXO6UkgILnEGi1gUH6sgVDhQYkrVoAzKELgsgvGK5SKbv6JwQBYBAObTRC8a4hYPQ/aZEkoOBtAhDnHcCyqolC50dxBnEz+NZwjddcxqlGK"]

def triple_2_4_12_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 71
    (checked_triple 2 4 12 71 triple_2_4_12_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 73 144 144 [
    "sKEAzxGlotJFrCDLo4VMG+Oy5iugqs0rFigGfUanOFH30Qmlgm4kIDEZv0hq4ATv2VjQwTDrAoBREC9g4AOL2KiYBti6sMCGMM3EAhRHa8E25hGAQAW4FCjSU9TnKXdoQkYjViI8g3gEEy5YkvBCvdYIwTAgU04jdEvdDorU7+dMDhXIVNBoufM+VjGsYWIEZjHIgSQJUwSEsVSBgQcQegwIbd6gaoFYdW0jhES9CCUjGUimdByvDL4EUDyiSYcA3xO/O+4mAOisY8QBWDK+q4IADwFaIBHxWww0KIWMMiUrAzqtQECAHRIciqRoSEaQqIACKwUnDnSkIlMI"]

def triple_2_4_12_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 73
    (checked_triple 2 4 12 73 triple_2_4_12_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 79 144 144 [
    "CC2E4Hj7acrFwMvAJQ1gHaG5IYigVOAinhHfA6R3QDgiwRTml2uRRAkiOTysQwbGNgqYweJzJokTRjGQChQH7KRIlAPauYKFQlC0oU5kmBv5hRmBUyFgXniwWdyGplmA66UnUbeUIxOemECiYvNz8Q4FHnf+BC4HbIHVrnKKM5QwTEJoqBjonOAfsUZyYbSMjTPOdUdZiFDSyRiSBXAX+ICySxSYQgDWx+srIJaaCVAxFR5WqBHOOuCeEhSKBeUhyIE9CST2AVIzwSRqMZMkTQvkwEIDIicK7ghiiAM+koAukTGuICti8c9rVCNOA2ESQUYQ87FGars0Ihui"]

def triple_2_4_12_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 79
    (checked_triple 2 4 12 79 triple_2_4_12_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 83 144 144 [
    "ee872ylkiSJzSTIpojmLNj24CpPYD2IV5gXDCJbGpQDvB4AIhHsIhCNZFHMTkFoHLahZSSuCC8IUVHVZITzmsqlLhLongCZlkSiIhwlPYzOWDoICwcOUyva4m9o4TMA9kJKBIhgC6GxZQcdwgJQleId3xadEBgmEWeA87RvbYqhCHEILIsKEkDWWJznyPN6o0iKjooJ9lmKQyU81qPM3FZDOpDkoKiLDPZEQXhFoIKF3KUFr98JJOCYMEUPQFOqIUhc24tUViBIfBpzCL4AyUDqgmwZB6xEa8ESYyUQn0pGES3W9qzmjL5ZCKwhXEpihhHbECInyeEBoQ0CH"]

def triple_2_4_12_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 83
    (checked_triple 2 4 12 83 triple_2_4_12_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_12_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 12] 89 144 144 [
    "HZSFDgfAEdx3pnKKyCDiQOJEwYpgBHazQDCEGkDbDVBzIYAGJKN5TCDJXJUcTMlX9Ey2UUwa6zgjFAaMRD0cDcQwG0MNMQlKLppiB9lgGGbURVFnVWZFFxCl41JRhBsO1rIwITYSbTEWBUVwxQZUDNa6LDBFZzCxWLDAg4MIl0oIFAaAqsy2CKFRFIVyLWie10DYfOEw4vDRJ1rS1WI8cl5rmtCKrqhWEmSblsS28JEbpMJRAZXSZQNW510UUvUzQMH/YB0CzAEUYpDpUamuZJtIAskwaoOVnFUEgYr2REEpoVo9Tx1psIqS6Cgv4sZQFrMQ6z5NLHYB42ko"]

def triple_2_4_12_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 4 :=
  sieveEntry 12 d 89
    (checked_triple 2 4 12 89 triple_2_4_12_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_13_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 13] 13 144 144 [
    "LAAAAAAAgAAAAAAAAQAAAAAAAAHAAAAAAAgCAAAAAAAkAAAAAAAAMAAAAAAAACAAAAAAAIAAAAAAAAFAAAAAAAwAAAAAAAAQFAAAAAAAQCAAAAAAAAAAAAAAAAEAAAAAAAwAAAAAAAAkAAAAAAAALAAAAAAAgBAAAAAAAIAAAAAAAAIAAAAAAAQBAAAAAAAs"]

def triple_2_4_13_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 13 d 13
    (checked_triple 2 4 13 13 triple_2_4_13_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_13_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 13] 17 156 156 [
    "o0BgSinjsABH4JEEVotKOB84GGxJpaGoYAZEUgIWOIEBCHXS9EOgB0GtXC+cNRQlIKz6dODhxwImE5gaN2h9UPSjpQE1ZJMADE8WKEwdQo2qxSDRKwCFzDocLXCeAMxzBGC4AEgNiJxAPDg0aJ3DxOmGJwWnF7kSMRyICBlrMWrQZgMgRYtALEskEHSaQgHjZdICGTFgmGj9EtFpYelwoNIKDYMaJIIQGPnwxAE2RBeL4osIHIBtQGXAwUDFJVALYQBO"]

def triple_2_4_13_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 13 d 17
    (checked_triple 2 4 13 17 triple_2_4_13_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_13_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 13] 19 156 156 [
    "R5YIgnzqBbOHECOCwTVGjYR8gPS7MgpBppGtIEaMIRJKiOpkJdhCo9Cnj59ErCsterUKtKCRQuKjjTpMwzj1OqXihIw0LkguFENeDBslGuxgAYBxZAREj5oYjHokeHJTueFRr9MlCkZYKlxAKPASmaNSE8aAy4dWNJrtMMXBMIOS41SJmZoAkWkAJHSIBkjWTOipA8sUFSERKnIJNOuRQFWn4i9WAwikiylAtiISQyOlDoBaJpBteRI04aIB4UEGVTRE"]

def triple_2_4_13_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 13 d 19
    (checked_triple 2 4 13 19 triple_2_4_13_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 7 155 155 [
    "DAAAAAACAAAAAAFAAAAAADAAAAAAEAAAAAABAAAAAAAAAAAAADAAAAAAAAAAAAAAAAAAAABAAAAAAWAAAAAAYAAAAAAwAAAAAAAAAAAAAAAAAAAAgAAAAAAYAAAAAAgAAAAAAIAAAAAAwAAAAAAYAAAAAAg"]

def triple_2_4_14_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 7
    (checked_triple 2 4 14 7 triple_2_4_14_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 11 168 168 [
    "mChiDZURlGGMzUGiHMyZGSFIQcjpmaHUHlJAkWGmBp2R0cFgWSDaSEVVgUVeXoTojpKapQlWqGqoCWBU3YXKCNAiXUaUGR2ValGUoWXKplKS0l4pgApY1oTMhkKUVFqZIUnNqciKJpQYGonCDVCm0E3czNyUQcBQlFpZJczBjZlSJmBW0VkqYRIORUxQZalBSWhZIIWZaeyAEmoM2EIMnNSoBG2lpEnY"]

def triple_2_4_14_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 11
    (checked_triple 2 4 14 11 triple_2_4_14_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
