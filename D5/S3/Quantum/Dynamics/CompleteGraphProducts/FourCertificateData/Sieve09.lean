/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve09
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

private noncomputable def triple_2_7_9_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 9] 13 189 189 [
    "qV5Yze5VikZAEq6ysuMxGbLUHXJknlkK5pMwFpHhHK7gyEBI6gBQ6aCuVuYVExjUWM7kImIikCqE1YyFoyEvDCjSMVhFCtsmrAFxcJHlhJQZIPKyMTBqLjUpFKsinwXM4FHxIPZi4ClaGJiRSJhEEMsMIgcgwAaFxSzJQE4W6BiJEHruZp8YqJcRYtYgVZcmre6hSMGKnQTpzkSO6iscjdGO4klKTpBD0eHxzKmyAp5VYe3tWixlLhUyHmDf"]

def triple_2_7_9_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 7 :=
  sieveEntry 9 d 13
    (checked_triple 2 7 9 13 triple_2_7_9_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_9_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 9] 17 189 189 [
    "Fnj8eGnJcGGBsAOC455IhEjAPEEg4CLwKVUAXYhIm3Deeq2wgcNToFWKHQEYPwqRGKDaFIw3LwMIiJZYwiwlemCkMCjF4YaFRK0MCjTUAujZdCEYiEAlQIBVnBBdcJBi0MDFwkQlBJwANTJpGKYC6IplKNKHRAZMJCpYKvxq0EHwoJGET6BVJxIFAJzjBYwjDYerSbdWkiDdALWwJen36hUlXrtQJGrtYK3B6gwxg4Gt2DVQMkKJKQzDkYsUgIeJmA8gFVh0ABkiUUsGrcIMSocetiiAbPh7wAOSzceoFQ4ME2hlIJ1jMYkjpAR"]

def triple_2_7_9_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 7 :=
  sieveEntry 9 d 17
    (checked_triple 2 7 9 17 triple_2_7_9_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_9_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 9] 19 189 189 [
    "wWUCgBkDANDWA2QtkZdWPlKRYFwb1IBzTxMyV58YSQyoguQC2OvwZJemoEMelUg5KLmSBVPmhEIFJDaeCpQlUykrENMi7tkunUuOAWslAt4D8EOFzwQvIQBTpkohUDIyBAPRECTxkCyUvlbElgnpEXGITMKJn8wICgJOUAzp5iG2gFOwCEJlhlLBQQ2KeQS3RATHWKhAy0QqCLip1UnBDBSL3DxMiHTYcAJCBMSERUCKUc4YMEq0WhWM1UCAR8iFoykGlFIsElHxlaAARSImDqUkjnDteMAQIDrVJUcrmTQYogCIgnABuaS0pwU"]

def triple_2_7_9_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 7 :=
  sieveEntry 9 d 19
    (checked_triple 2 7 9 19 triple_2_7_9_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_10_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 10] 5 201 201 [
    "EAAAABAAAABAAAAEAAAAEAAAADAAAABAAAACAAAACAAAADAAAABAAAACAAAAEAAAACAAAAAAAAADAAAABAAAAEAAAADAAAABAAAAaAAAAYAAAAYAAAAQAAAAQAAAAIAAAAIAAAAgAAAAQAAAAQAAAAYAAAAYAAAAQAAAAYAAAAYAAAAQAAAAQAAAAYAAAAIAAAAQAAAAg"]

def triple_2_7_10_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 7 :=
  sieveEntry 10 d 5
    (checked_triple 2 7 10 5 triple_2_7_10_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_10_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 10] 13 210 210 [
    "zRTVHb2ZEwFBgG0VqZKl3hRAhyZB8tLLIyLh6B3WUIMFJNEH6GlZma8pmasyIm5y1NVM5iRysoiFmQxhKEcgXkHeYkyZ6ujhRuZoigADbJmJiUyQ3cwKmMlULAzxFzQFhoVeyNMc4GXiIX3MsEBHFITBgtFPWEWhMr7CrJ4ACTkkqe3I6wBkqKMdhaJoSEKbGuClzqKLJKKXJj6sQBCIqwQwMrRMDyjoQQHDCDZMgq4RVdpyaxDOGUryMTctTNQwKXETBA1c0dAZGjkM8UHMZYjk"]

def triple_2_7_10_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 7 :=
  sieveEntry 10 d 13
    (checked_triple 2 7 10 13 triple_2_7_10_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_11_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 11] 7 211 211 [
    "AAAAAAAAAAQAAAAAAAAAAAAAAAAAAAAwAAAAAAAAAABAAAAAAAAAIAAAAAAAAAAEAAAAAAAAAgAAAAAAAAAAGAAAAAAAAAgAAAAAAAAAAMAAAAAAAAAADAAAAAAAAAAAAAAAAAAAACAAAAAAAAAgAAAAAAAAAADAAAAAAAAAYAAAAAAAAAACAAAAAAAAAgAAAAAAAAAAFAAAAAAAAAo"]

def triple_2_7_11_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 7 :=
  sieveEntry 11 d 7
    (checked_triple 2 7 11 7 triple_2_7_11_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_11_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 11] 11 221 221 [
    "HAAAAAAAAAAAAAgBAAAAAAGAAAAAAoAAAAAAQCAAAAAACAAAAAAgAAAAAAgBAAAAAADAAAAAAEAAAAAAQCAAAAAABAAAAAAYAAAAAAQAAAAAAAFAAAAAAUAAAAAAAAAAAAAAGAAAAAAEAAAAAAAmAAAAAAAAAAAAAAKAAAAAAoAAAAAAgAAAAAAAKAAAAAAcAAAAAAACAAAAAACAAAAAAEAAAAAAQBAAAAAAFAAAAAAAAAAAAAgAAAAAAAEAAAAAAYAAAAAAwAAAAAAAAAAAAAAgAAAAAAQBAAAAAAH"]

def triple_2_7_11_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 7 :=
  sieveEntry 11 d 11
    (checked_triple 2 7 11 11 triple_2_7_11_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_7_11_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 7, 11] 13 231 231 [
    "Ja3lkOmKFwqS1t5e8Jspok1g0KjpXJcKaUEkEmEBYpIRFWptxNZeJjHPcWFRYsCFiQGF8K7S0wjBiaBHFE8iCfSRTBGA8lHOstZpMQAKWWbJRFHMMCRChVMa5wJuHnSYDS4m3V5BIU4d2JHqIxEfpwhZadpGMjldhlDImVDTIxCnSYaizpFlXY8kCm2OFgFTCOcEXxjg6UoGmEEQGHRWsBRsXlVG2aAobEFeEEHuXiEl2IMDnqCSZo0i3syhsVJIppkNUcWqGEEVqtlRXqSdSGzJspVuZIzQyAJQ5M6wTi5e7NCfmqIN"]

def triple_2_7_11_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 7 :=
  sieveEntry 11 d 13
    (checked_triple 2 7 11 13 triple_2_7_11_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_8_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 8] 5 64 64 [
    "ggEjTYKYQIZUQcZLhhaMEMZMRUZRIYUgRQCUMgZgQgkKYhcgbKSSahjbijKiQIjY"]

def triple_2_8_8_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 8 :=
  sieveEntry 8 d 5
    (checked_triple 2 8 8 5 triple_2_8_8_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_8_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 8] 11 64 64 [
    "aoYGoZSECgDmlmCNWC5Y5QFKldIWCgZqjdSG0cVh2E2kiRpp6l5BWBqZTmWOFCzQYgBWkSoopUIhiGVSyMHSFC"]

def triple_2_8_8_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 8 :=
  sieveEntry 8 d 11
    (checked_triple 2 8 8 11 triple_2_8_8_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_8_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 8] 17 64 64 [
    "A4yAHvCwgEGoZJUiyZFOJERMMA1YQaQ04lIwXz4GJHBmIwUQYEoUDGEsiYROgSoVEFWrdaiX5YIITrBJKSS5EKy6FSA4aQUvE5lIIoD2IiE"]

def triple_2_8_8_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 8 :=
  sieveEntry 8 d 17
    (checked_triple 2 8 8 17 triple_2_8_8_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_9_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 9] 7 216 216 [
    "WaIYdIVyhQWzZzVuKJG0UyUwoMpSj0IdQMdTWjNLQdwCMZMOAhSQuSdMOb2ZYizqTgUYq2icKVezjAczyQJIrN1GZL0VJrhRFKWUGlwMWSOYbLoIMocT1YaRNRcirtCWeTeQgulMxSA2cJur2eabBKFicqCllFCDBbRtokJzMKaNjrTuqGpGGNw0OudgewbYKZhETalxbKrzBe01Epgd02cQ"]

def triple_2_8_9_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 8 :=
  sieveEntry 9 d 7
    (checked_triple 2 8 9 7 triple_2_8_9_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_9_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 9] 11 216 216 [
    "yJmqGoHpXczAXNRMaQHOIY6NiUlUnVEJGQFejmRZwlYWACGeQgIVFJJdVSGoAKTcjoJqSlCoQqDKINXFiiGeUqAoFpxYHVAKAWaC2kHh4dXA2IgYjOjoSAUehZRRmCJcwAmNIeQU2k4QwImNIeqIKI4IYiVBYUZWSOoVGoCW3FxFoGzcKMhhQMoglJ1E3J6FJAQMGSIdkqRagUWVZOqqmaCFAKnBJEkUGGDohooVVkgFmeKgVAJMqFFhWNnZIpgikRkaaBZIFi1koBBIABIS3JQNIFHlApIS"]

def triple_2_8_9_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 8 :=
  sieveEntry 9 d 11
    (checked_triple 2 8 9 11 triple_2_8_9_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_9_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 9] 13 216 216 [
    "bZwuDSseLGVAyQaCWUWSDhqAFcQKMb2mCS6NDDpwzpJvBj6QwBRSVtDHQJkVgsWJZV0yiREfXWUaWOiAwySIxklUZJJzMWpFnicKyJ4NSdmIDiyQKMFWklEQHNIU7h0gpoFwHaaEiJDflegg1EARnWixkuzC5VGCxOBWXpWCDwAmiEBhpWGfakiWRx5kSd7EJOxMaRIcZlUxStiZ3qnMcsIyEUotAYrCBhAA2a4OZRyljR2MQcggBTYmyKyIVmctIUUSrKLszWJQxkblCjEcTqoZsy1NEOAn"]

def triple_2_8_9_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 8 :=
  sieveEntry 9 d 13
    (checked_triple 2 8 9 13 triple_2_8_9_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_8_11_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 8, 11] 11 78 78 [
    "DAAAAAAgAAAAAAQCAAAAAAEAAAAAAUAAAAAAACAAAAAAHAAAAAAEGAAAAAAYAAAAAAgAAAAAAABAAAAAAoAAAAAAQCAAAAAACAAAAAAU"]

def triple_2_8_11_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 8 :=
  sieveEntry 11 d 11
    (checked_triple 2 8 11 11 triple_2_8_11_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_9_9_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 9, 9] 11 243 243 [
    "pFFIkdyk1dXqxQzMqhJelaTCiGDgJlxgDmIJFpVMiagNhaHR2EhmVqKAhiJShVxZDmpApdhUgARWHcKSGVhWKF4gUKqk1QqlGaCNDVBZSJiK1RSB0kJKXoZiVMDl2cKSZNnQqIXYiCQVZkBl2BCcWqjZqdyM1g5oRdlmBcjiXRBiIJZNVViakhhoFBnkFY0QZZlR2cxIRWnoTkncSlnFHq3NCZYpnOTABcEJhSJRIWhqqZ4hQEIqpOwFydGEoGVkyhSUiEHBiaBMpqzNASXkHJkcwBTRUGIJ2lxQimmqShqBwMRFVGoAKIYYEiGKKRDdBZ1I"]

def triple_2_9_9_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 9 :=
  sieveEntry 9 d 11
    (checked_triple 2 9 9 11 triple_2_9_9_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_3_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 3] 5 8 8 [
    "kIUigCBi"]

def triple_3_3_3_5 (d : ℕ) (hd : 5 ∣ d) : Entry 3 3 :=
  sieveEntry 3 d 5
    (checked_triple 3 3 3 5 triple_3_3_3_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_3_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 3] 7 9 9 [
    "WW0xdLEDM"]

def triple_3_3_3_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 3 :=
  sieveEntry 3 d 7
    (checked_triple 3 3 3 7 triple_3_3_3_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_3_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 3] 11 9 9 [
    "jCwNoJXeBaxE"]

def triple_3_3_3_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 3 :=
  sieveEntry 3 d 11
    (checked_triple 3 3 3 11 triple_3_3_3_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_4_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 4] 7 48 48 [
    "qe1ZDkQSgzmTzQVTuCMYLwdJrWejYmKsSeMuIdeAcsuRRdaJ"]

def triple_3_3_4_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 3 :=
  sieveEntry 4 d 7
    (checked_triple 3 3 4 7 triple_3_3_4_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_4_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 4] 11 48 48 [
    "meoQ5IyYiKTl2IThRADK5JHenBCRBWCdpJ1MyV3QlZQWXg1ZniEhANGqJMJFIN3g"]

def triple_3_3_4_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 3 :=
  sieveEntry 4 d 11
    (checked_triple 3 3 4 11 triple_3_3_4_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_4_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 4] 13 47 47 [
    "Vm5FSGGcQCVGVJoEWOWa2GYxFDIjsdAp7SgS5gDOMHjUgVyGxh5Q3xMpqC4ubAI"]

def triple_3_3_4_13 (d : ℕ) (hd : 13 ∣ d) : Entry 3 3 :=
  sieveEntry 4 d 13
    (checked_triple 3 3 4 13 triple_3_3_4_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_5_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 5] 5 11 11 [
    "AAAAAMAAAAI"]

def triple_3_3_5_5 (d : ℕ) (hd : 5 ∣ d) : Entry 3 3 :=
  sieveEntry 5 d 5
    (checked_triple 3 3 5 5 triple_3_3_5_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_5_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 5] 7 29 29 [
    "juAVEQzOQMzuyMi0MNwYUiuyuVEiR"]

def triple_3_3_5_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 3 :=
  sieveEntry 5 d 7
    (checked_triple 3 3 5 7 triple_3_3_5_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_11_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 11] 19 33 33 [
    "F4SmUAkZEVg454CC4BWAQgIKDwFJJVmBUQaRVDgCCJaJWlnIZGN4Q5Y"]

def triple_3_3_11_19 (d : ℕ) (hd : 19 ∣ d) : Entry 3 3 :=
  sieveEntry 11 d 19
    (checked_triple 3 3 11 19 triple_3_3_11_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_11_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 11] 23 33 33 [
    "m4RSkEKNWlwJg+GjDzGpwzTikn6Z1IH7R8cNoMJZM2qxgSWlusUHVik"]

def triple_3_3_11_23 (d : ℕ) (hd : 23 ∣ d) : Entry 3 3 :=
  sieveEntry 11 d 23
    (checked_triple 3 3 11 23 triple_3_3_11_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_11_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 11] 29 33 33 [
    "Pt5wkJ6ykSHYWrgx1bdhmI60MSQaLtwHqBOm9o4u5M/EKvnxK4XLXDa"]

def triple_3_3_11_29 (d : ℕ) (hd : 29 ∣ d) : Entry 3 3 :=
  sieveEntry 11 d 29
    (checked_triple 3 3 11 29 triple_3_3_11_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_11_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 11] 31 33 33 [
    "8W4aENrKYUxJFx1nnXMONTbMFw5d+yR9MSSQN1IItRpfPlLQBJPhSKs"]

def triple_3_3_11_31 (d : ℕ) (hd : 31 ∣ d) : Entry 3 3 :=
  sieveEntry 11 d 31
    (checked_triple 3 3 11 31 triple_3_3_11_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_12_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 12] 5 144 144 [
    "TbSaMAZIBQKIkTBDSAcYjJLhcbQcCgBEIZbKUcAMcbZZiUgUDIcUMRABRkJcjhAkEhIYIRUjbSbThAUgEYjgJSgJkcbZhKAMhQjBELiTiEAZAiKkLCiEkaSjDgajLSDRLQiRKMAJBMgQgcZK"]

def triple_3_3_12_5 (d : ℕ) (hd : 5 ∣ d) : Entry 3 3 :=
  sieveEntry 12 d 5
    (checked_triple 3 3 12 5 triple_3_3_12_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_12_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 12] 7 144 144 [
    "oDRulQyAklwLMTIayaayKNasDIjVwo1UFSQSUyAocli1dTwMGoxEaYRYbEkxsCkhIWhJcskipDRulQyAklwLMTDqm1KGt0JbbGouhClqt1jMqrFUEykdJjNiYDulwEMRQbjxsCkhIWhJcski"]

def triple_3_3_12_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 3 :=
  sieveEntry 12 d 7
    (checked_triple 3 3 12 7 triple_3_3_12_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_12_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 12] 19 144 144 [
    "FohAAk0x9OsFTeaJzbliogIEkOooRQySCVeLILFVNUiAZKybgWhH6BXIJjhAlRx8Ah2S8QoiT6QhWI6OiE50gPEoYUIWLGaREBFZII4AOR0zQSm2SYCSxbAIJpwBAuxbVeEFx8iDRRNYp2RtUB55EYKIQCJQHKIZghT5MgwzEZoA7cUohqASF15pGlAYdgJkrROCjSmkOw6EMSYsYEFgDoMuyp0iFFQAEtyRyQygzIHQzJBY"]

def triple_3_3_12_19 (d : ℕ) (hd : 19 ∣ d) : Entry 3 3 :=
  sieveEntry 12 d 19
    (checked_triple 3 3 12 19 triple_3_3_12_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_12_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 12] 23 144 144 [
    "Fzs8skhFhmAZV4UvkNahqqzxgVzEYc2HwMdRWxKGnUbYLzllIOCq8seLgymWkwrcqr1RYh0yksIVJapcTSFRbWzqgEnlR1KpnTWkLzspYkZKGoLmyWLiqaJFRVAKM2ipWDgDbhSinpZmJGKGrVXrSTVoD1GyTARoSi9McvGxVBPg1YjDZaaWDYYJeFEwyQ2VF5IEIsegxAbNXwh1UWwE0GcmnhOoCLMaqHoKMZiqhgGPkRQf"]

def triple_3_3_12_23 (d : ℕ) (hd : 23 ∣ d) : Entry 3 3 :=
  sieveEntry 12 d 23
    (checked_triple 3 3 12 23 triple_3_3_12_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_13_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 13] 5 78 78 [
    "MJiYBAgSChcBTRiUCUDbSThScJMgbETLiCZkYIUikLQEAILQRaARQbKIMiMZcUZLITDCEAjLDUJQgZ"]

def triple_3_3_13_5 (d : ℕ) (hd : 5 ∣ d) : Entry 3 3 :=
  sieveEntry 13 d 5
    (checked_triple 3 3 13 5 triple_3_3_13_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_13_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 13] 13 53 53 [
    "MAAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAAAAdAAAAAAAAAAAAAAAAwAAAAAAAAAAAAAAAAAI"]

def triple_3_3_13_13 (d : ℕ) (hd : 13 ∣ d) : Entry 3 3 :=
  sieveEntry 13 d 13
    (checked_triple 3 3 13 13 triple_3_3_13_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_13_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 13] 17 78 78 [
    "LhJJMhEZVaARhlGt0S5ctDa0UGHYEQlkTsQAgQ4Ov2ogYBzoAGQFhlQPw5RGFCJxMjyzVeLnSQOgCxUMJVDGYnFsxEsQz9CE0CCesmh0CnCbogomxNACn6dUGQzUQiS58g"]

def triple_3_3_13_17 (d : ℕ) (hd : 17 ∣ d) : Entry 3 3 :=
  sieveEntry 13 d 17
    (checked_triple 3 3 13 17 triple_3_3_13_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_13_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 13] 19 78 78 [
    "NmxJVlnE2Yr1zBOCYBKBHmssenlRokAZpZcgjEdkKgBNGmFcNKtUB9UDgaFUj0IJQSiYZgoiRGJKVp9avVjsIPmCGQim8AcGgMuKRJRBBh4QQGgQKUKJXocWJwyNWJUCZK"]

def triple_3_3_13_19 (d : ℕ) (hd : 19 ∣ d) : Entry 3 3 :=
  sieveEntry 13 d 19
    (checked_triple 3 3 13 19 triple_3_3_13_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_14_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 14] 7 113 113 [
    "EAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAAAAAArAAAAAAAAAAAAAAAAAAAAAAAAAAAIAAAAAAAAAAAAAAAAAAAAAAAAAAAY"]

def triple_3_3_14_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 3 :=
  sieveEntry 14 d 7
    (checked_triple 3 3 14 7 triple_3_3_14_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_14_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 14] 17 168 168 [
    "hHZ8UBSwgglQrgYhlhYGrAhVePToEQFwzpMwHoVKulDKMqDJkgA2oxSOAzEWCoDEaCm6MEIwyhILgJBXForBKHBiFMEA8xSAQCGIjCTAGogbQMnFpZYKzTsAoyjYckHzMSBFRoSpxDsYMmCyQL16NMk1hMaLxT9gilqRYs36UetFiMWEkaMMIQp8gCGaBcQjIxWpTztGt1BNKMIZVYAAJxegXzxglmw5YBRxEKl2p9UwH65MlnZJePIZkENFhBfEoZFAKhpATFzDiOOSZROHkBEe"]

def triple_3_3_14_17 (d : ℕ) (hd : 17 ∣ d) : Entry 3 3 :=
  sieveEntry 14 d 17
    (checked_triple 3 3 14 17 triple_3_3_14_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_14_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 14] 19 168 168 [
    "uj09CI5BqiqYJFFH0CFEAFwAeEzL1gEhJuimXQNgOXaoIJ3ICkrCyEfsCRaUxYboYn2SIYCVTBGuwx4IlG0xUgEYReqiJQipTL8MFIUBQGHJFLh2RpCJYx4OmE8tOxnEBaqHxUgCiE2WsnZVaJzTCZQGawOvkK1OAIQAKORB6aIzxVYRlRIZNzgwOvk40GDoLUAjzysYORQKhxUplQKxSOMwBAyMNCD+kABDcMkkJwkK4hIkoxggaljrRGlSYtGI1TSESk64EtDsACrDT+UGGUFc"]

def triple_3_3_14_19 (d : ℕ) (hd : 19 ∣ d) : Entry 3 3 :=
  sieveEntry 14 d 19
    (checked_triple 3 3 14 19 triple_3_3_14_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_3_15_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 3, 15] 17 45 45 [
    "oAcNOKSKpWQSIpQllhkcvwS9IKnCNgEFgYMtkjsMCYCpcNFyoOMYpFMinIdQpDjIGHopQAFIkdS"]

def triple_3_3_15_17 (d : ℕ) (hd : 17 ∣ d) : Entry 3 3 :=
  sieveEntry 15 d 17
    (checked_triple 3 3 15 17 triple_3_3_15_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_4_3Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 4] 3 57 61 [
    "AAAgAAAAAAAAAgAAAAgBAAAACAAAABAAAABAAAAC"]

def triple_3_4_4_3 (d : ℕ) (hd : 3 ∣ d) : Entry 3 4 :=
  sieveEntry 4 d 3
    (checked_triple 3 4 4 3 triple_3_4_4_3Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_4_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 4] 11 64 64 [
    "1cUiRZBCKlDWQYoU3VadgEEiqAzVFq1EDhmVIMVK2lIKhq3hpGkKIVCAUYaUIZaiHUgqqaAhYNCQnYpR4VUWYA"]

def triple_3_4_4_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 4 :=
  sieveEntry 4 d 11
    (checked_triple 3 4 4 11 triple_3_4_4_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_5_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 5] 7 79 79 [
    "gUsW0IV0qqEWSZbBVUQrluMEJzGx2RmtLaZOsQpJSROOS1ioFGhj2GeZQ21WMIlAqQoINwFoMxJkFUT"]

def triple_3_4_5_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 4 :=
  sieveEntry 5 d 7
    (checked_triple 3 4 5 7 triple_3_4_5_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_6_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 6] 17 96 96 [
    "GlAZYLUZBgwUK1MPBipUjnSxCJCEZWlwiBQPnipgMxRZcv3jdChFjFQiizVOlHCwMLgy9ULmQRGNwZ0YAySBfLyaoMIQCogMG7NaQSxsMvHTsSkRSUUgmC8ChjLAbogIoGE0bQSsVjdOvFk0grVBAdkm6xUHQCea"]

def triple_3_4_6_17 (d : ℕ) (hd : 17 ∣ d) : Entry 3 4 :=
  sieveEntry 6 d 17
    (checked_triple 3 4 6 17 triple_3_4_6_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_6_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 6] 19 96 96 [
    "wxSJSMZMpejI7FTEUKuAtRyBhL3TcegU6EWIkR0SgBjhenVhxQLGoZKSp78YClpVYDDSBesUM8gLzRIHKVB1WOFIBcyVYtWyUzocvHo5QRzKBbi2SuGuoEGZIIsBOx4QVQgx6oEMVCsWKpIdGvGpgeDDKNepIh1k"]

def triple_3_4_6_19 (d : ℕ) (hd : 19 ∣ d) : Entry 3 4 :=
  sieveEntry 6 d 19
    (checked_triple 3 4 6 19 triple_3_4_6_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_6_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 6] 23 96 96 [
    "FZgwU0XCEQJCKlYSzBygyklZss3rSN2RNqiVJUUSrKayqqC9sEVlqOAywb0ovgjFSOJjJMkITmSrK4QJpHdpgs67ILByQyUUHC5ET3hJXCYQ4goYlgAEJjagqT6gQFo9VAoFh0CQ3kJtNpVsYpaaWJh58tSEIoFc"]

def triple_3_4_6_23 (d : ℕ) (hd : 23 ∣ d) : Entry 3 4 :=
  sieveEntry 6 d 23
    (checked_triple 3 4 6 23 triple_3_4_6_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_6_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 6] 29 96 96 [
    "pqFqArHOzyONqgWkKe9WW0ZP4rngYU42heeE4hxG4ClwXwrQMLIJ0W2xsGzZqLZRTcQAuX2W1lJGFUZUDcVxBSozsYFdq2YLSDkxEUcBsknTw0WmwpO8lpKcOExCqlR1sMSd7RTBENv1P4SxYRu9kClWbQgboDuh"]

def triple_3_4_6_29 (d : ℕ) (hd : 29 ∣ d) : Entry 3 4 :=
  sieveEntry 6 d 29
    (checked_triple 3 4 6 29 triple_3_4_6_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_6_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 6] 31 96 96 [
    "wEJoGHU+UBV8C6XSSnAENmfZWNFM483jL2gxb01GwRRvVOjdwjUu517wKmYBmbLvqd3Ex8Co7IlDKcOgPykHsIhwUneef5WGf3IOOG3y8WdgdXm71pMVs/GnBdqmZjLoBmZiUBEXodAnbMfcXTKcIrrjvBReXh4L"]

def triple_3_4_6_31 (d : ℕ) (hd : 31 ∣ d) : Entry 3 4 :=
  sieveEntry 6 d 31
    (checked_triple 3 4 6 31 triple_3_4_6_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_7_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 7] 7 106 106 [
    "CAAYAAADAAoAAAFAAIAAAGAAQAAAEAAAAAACAAAAAAGAAYAAAAAAQCAAgAAAAAAIAAAAAAQAAAFAAgAAAEAAIAAADAAIAAABAAYAAAEAAg"]

def triple_3_4_7_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 4 :=
  sieveEntry 7 d 7
    (checked_triple 3 4 7 7 triple_3_4_7_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_7_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 7] 11 112 112 [
    "BqmpIFyIJhDYzMEBVcxQaqHowMqYVOZqzMWhIZqEYQTeQWld0MCOGCRNEeqdTC2dBKRYICooqNSmDRTaZCjCUeSE6hVSBqGVjmJihMVFJaUZDNBagWpRDmTYgRSdakhAUZCmUoEWVCpq5kAYXMEl6A"]

def triple_3_4_7_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 4 :=
  sieveEntry 7 d 11
    (checked_triple 3 4 7 11 triple_3_4_7_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_7_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 7] 13 112 112 [
    "MpFPLj8WCbrc4JGMbYzkpiYp6xWpatERkhXx3gLAHXFJCqGoAgSwJaCcMgjmxQJkyZ2RBMycryCF5OkdswCuMU7ElkDsndrBlJkeIXYaUJ0JVIVFAzILktKuxshs1oBhjsISba3Rre4aJi1FKySFJC"]

def triple_3_4_7_13 (d : ℕ) (hd : 13 ∣ d) : Entry 3 4 :=
  sieveEntry 7 d 13
    (checked_triple 3 4 7 13 triple_3_4_7_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_7_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 7] 17 112 112 [
    "hBTEEKgbdAnnooYChyhIClrpaMRbROgGRBdKwgVUs27JankpMQLyDmUL3DIUQUgMYOHIQGqUh9IpSLASMoiBRjRBBBQIx9QvlbRaOSpVALHBwGFSBGIjDxQSDYR5Eth7gcPIZZarXSsaE0BqIFGrxeEy6FWIoBqQDhC+QAGb8UJjJAUkihhcuhBYMqA"]

def triple_3_4_7_17 (d : ℕ) (hd : 17 ∣ d) : Entry 3 4 :=
  sieveEntry 7 d 17
    (checked_triple 3 4 7 17 triple_3_4_7_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_8_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 8] 7 128 128 [
    "pKBNUWLqluNZFsqm0uSNIpqpcRSJCjhUOcGKMOGMCqFFpldKDuNWQsFryQqkplbY1hEmVihSMoQpuxFgzBwrTDAqLsxxSzpjDpKCATxiulqAxpKEGUeUc0WYOrTBaL2w"]

def triple_3_4_8_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 4 :=
  sieveEntry 8 d 7
    (checked_triple 3 4 8 7 triple_3_4_8_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_8_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 8] 11 127 127 [
    "gGEAYeylFYDlZEpKSFmRBURFgKocAJFQVKkkSCGiqE6h4UiRQOaa4ZTZAlJOTiSEVhWaaRjhHk0khqiBFiUKWMoCQaRixBlSJU6QFQXpCggAUiyU6F6IYpGK6YplqgFCjO4lIRZSRoVNUajaDOWEhBykHATiaWhBjcoigEhhTC"]

def triple_3_4_8_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 4 :=
  sieveEntry 8 d 11
    (checked_triple 3 4 8 11 triple_3_4_8_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_8_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 8] 13 128 128 [
    "DOsFMaFizY8VRwIHCBYtAbhBoIDh2QTgGSGGiQCjAuYJ1FwJyamsWG2ZomhgGYoK8FqEgCFZWUwO4ETGXghxXUCNoOSWjZArHRkRXmMxGXbcklkqYkMFQw4yiQrxyOiWoCoEUoVQilMWlhsAWGxllqrKZYAO5U0k7u7CzIkRbKE"]

def triple_3_4_8_13 (d : ℕ) (hd : 13 ∣ d) : Entry 3 4 :=
  sieveEntry 8 d 13
    (checked_triple 3 4 8 13 triple_3_4_8_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_4_9_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 4, 9] 11 144 144 [
    "nO5FhpSYWlRdKqmphdjhaRJKhQ1oHMZSTFZRqSQRTiEEimIQhJiGDIKOAcAQkhGEVSReVAKmUIpoSYgIQUGBYMyZDa4plVSFyIWgINaMRIUVWFiBHFCSjFWOGOmpKJBcWRAVYaiqqZmRxV0onMpGhFgaFhDQIeKg5kKpGIkYglWGDIgqSexlHFEpmcRRSKjc"]

def triple_3_4_9_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 4 :=
  sieveEntry 9 d 11
    (checked_triple 3 4 9 11 triple_3_4_9_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_5_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 5] 5 1 1 [
    "Z"]

def triple_3_5_5_5 (d : ℕ) (hd : 5 ∣ d) : Entry 3 5 :=
  sieveEntry 5 d 5
    (checked_triple 3 5 5 5 triple_3_5_5_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_5_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 5] 11 50 50 [
    "FE3ppC0RiiQV0JVWBiCGidXR0ZkFDUVa3gAGBa0ZAODMAUJawp3EoakqIRVkmJZKYWK"]

def triple_3_5_5_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 5 :=
  sieveEntry 5 d 11
    (checked_triple 3 5 5 11 triple_3_5_5_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_5_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 5] 13 50 50 [
    "VaHUoJEW7dKJbOMjhJUUzdrJwc1JIkKc8xMWAMgEUCcQMrkE7p7QsY7oQR5aDiJHgkC"]

def triple_3_5_5_13 (d : ℕ) (hd : 13 ∣ d) : Entry 3 5 :=
  sieveEntry 5 d 13
    (checked_triple 3 5 5 13 triple_3_5_5_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_5_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 5] 17 50 50 [
    "tmyBGQ4qhYg1iwQLTjtCmBrwQnUZcEAEslapVL0cGSjRSAXq4YOEhMaDRBBYrHLJcNUDmIOly1MAWZIWnwTB"]

def triple_3_5_5_17 (d : ℕ) (hd : 17 ∣ d) : Entry 3 5 :=
  sieveEntry 5 d 17
    (checked_triple 3 5 5 17 triple_3_5_5_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_5_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 5] 19 50 50 [
    "vlwwAlzh0Ml3blkgn8calXEBGMh6AgsCJ8eSEsBhvWr0CCBC6CSkRFXhkYMKQ5QdAkGg5UoWIlQhI0dEhgTA"]

def triple_3_5_5_19 (d : ℕ) (hd : 19 ∣ d) : Entry 3 5 :=
  sieveEntry 5 d 19
    (checked_triple 3 5 5 19 triple_3_5_5_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_5_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 5] 23 50 50 [
    "12DVHzV0mc2WMSLwZiBXSgQtsCxjGtP4ZKBSyzOCm35EsmFNcAsKltMtYwpMNKJWXD0LpsrF8hW1VrRQ2XVC"]

def triple_3_5_5_23 (d : ℕ) (hd : 23 ∣ d) : Entry 3 5 :=
  sieveEntry 5 d 23
    (checked_triple 3 5 5 23 triple_3_5_5_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_6_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 6] 11 120 120 [
    "gNJMqIUJkAhMnA1EYopWDFadnSIVTgEWWKHaHp6hRMVgZAiUaCgJik4clOgN4JSm1lQlEmkIVIjKUJ4oBJGITV6VKenInVUiZI6MEVycAGaMYi5QaE0ooRlpQglMZo1FFSRYUmHUamkCnR0JIgoh1ZYAyNKNmMhS"]

def triple_3_5_6_11 (d : ℕ) (hd : 11 ∣ d) : Entry 3 5 :=
  sieveEntry 6 d 11
    (checked_triple 3 5 6 11 triple_3_5_6_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_6_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 6] 13 120 120 [
    "WpGaJIourl6CxNrO4mRN5IWh7kIu3ynxjEYepmiRzF4VEw8FFOlSkG5anmax1xlaHQbuHiwN0ZkFYF2E5mogMcSaSGYEXqzKzV7iEtZy4BhBxGUi6N5SikQRFhjCKH5V0o1uXNrEoZQaEeXkUdByZBMGjszS2RLT"]

def triple_3_5_6_13 (d : ℕ) (hd : 13 ∣ d) : Entry 3 5 :=
  sieveEntry 6 d 13
    (checked_triple 3 5 6 13 triple_3_5_6_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_7_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 7] 5 61 61 [
    "EAAAABAAAAEAAAAEAAAACAAAABAAAAkAAAAgAAAAQAAAAgAAAAQAAAAAAAAAQ"]

def triple_3_5_7_5 (d : ℕ) (hd : 5 ∣ d) : Entry 3 5 :=
  sieveEntry 7 d 5
    (checked_triple 3 5 7 5 triple_3_5_7_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_3_5_7_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [3, 5, 7] 7 64 64 [
    "GAAwAAAEAAgAAADAAIAAAAAAgAAAFAAoEAAIAAAAAAgAAAAAAwAAAFAAQAAAFAAY"]

def triple_3_5_7_7 (d : ℕ) (hd : 7 ∣ d) : Entry 3 5 :=
  sieveEntry 7 d 7
    (checked_triple 3 5 7 7 triple_3_5_7_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 7 16 16 [
    "Jceyh2UbTpdVVZJt"]

def triple_4_4_4_7 (d : ℕ) (hd : 7 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 7
    (checked_triple 4 4 4 7 triple_4_4_4_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 11 16 16 [
    "iYaW0RUB1NimVl6QjRiQYC"]

def triple_4_4_4_11 (d : ℕ) (hd : 11 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 11
    (checked_triple 4 4 4 11 triple_4_4_4_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 13 16 16 [
    "cM4ChQ4EUaCEzhHaZmgkmA"]

def triple_4_4_4_13 (d : ℕ) (hd : 13 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 13
    (checked_triple 4 4 4 13 triple_4_4_4_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 17 16 16 [
    "O2wgGjmaVELWwNSvwi5aBUgIgnG"]

def triple_4_4_4_17 (d : ℕ) (hd : 17 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 17
    (checked_triple 4 4 4 17 triple_4_4_4_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 19 16 16 [
    "IZCeQPgB4eGGLAYGpbEBrSxEkyF"]

def triple_4_4_4_19 (d : ℕ) (hd : 19 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 19
    (checked_triple 4 4 4 19 triple_4_4_4_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 23 16 16 [
    "om8AiVzjFnC7rRLOxoCM0pbyEQK"]

def triple_4_4_4_23 (d : ℕ) (hd : 23 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 23
    (checked_triple 4 4 4 23 triple_4_4_4_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 29 16 16 [
    "R6AWrJpMOKjBkDq2cICqNFh1OyI"]

def triple_4_4_4_29 (d : ℕ) (hd : 29 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 29
    (checked_triple 4 4 4 29 triple_4_4_4_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 31 16 16 [
    "wqQ0XGnJ7MyB1o3HDd4mCObuvzH"]

def triple_4_4_4_31 (d : ℕ) (hd : 31 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 31
    (checked_triple 4 4 4 31 triple_4_4_4_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 37 16 16 [
    "eYLFiEQfYZDJEgbhLIQSUUhYHBYNCWHZ"]

def triple_4_4_4_37 (d : ℕ) (hd : 37 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 37
    (checked_triple 4 4 4 37 triple_4_4_4_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_4_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 4] 41 16 16 [
    "HQJNaKClHjjPlSjaoNPLJMYPlmbPVTVg"]

def triple_4_4_4_41 (d : ℕ) (hd : 41 ∣ d) : Entry 4 4 :=
  sieveEntry 4 d 41
    (checked_triple 4 4 4 41 triple_4_4_4_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_5_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 5] 11 100 100 [
    "ShjKHQHJoNoiTgFV4lHAYZhOodJAmV1dEWpCIBUkqYliDWGqZJReANwo6NplqBEBSBzRSmzcGoGVwEVFjpCeDgqklI4oVBmRaUSdaUHAYSycEgENocYZgZkoTlTNnEHaWWJmQA"]

def triple_4_4_5_11 (d : ℕ) (hd : 11 ∣ d) : Entry 4 4 :=
  sieveEntry 5 d 11
    (checked_triple 4 4 5 11 triple_4_4_5_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_5_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 5] 13 100 100 [
    "MMGg4cnS1CwiKaHHQNbmyNGXbq7Obm1Y7WBr4hBHVlmwsS1IMDCtnFVpAClmxI7lxYZCCVBvJq1ciR7Ohs0NLC1haa8hWFJSSlogUMggzebhYlWiUAMFrx6xjkCEIACyLCBu5B"]

def triple_4_4_5_13 (d : ℕ) (hd : 13 ∣ d) : Entry 4 4 :=
  sieveEntry 5 d 13
    (checked_triple 4 4 5 13 triple_4_4_5_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_4_4_6_3Data : Packed × Packed × Packed :=
  bezoutCofactors% [4, 4, 6] 3 91 91 [
    "CAAAAAAAAACAAAAAAAAAAAAAAAAAAABAAAAAAAAAAAAAAAAAAAEAAAAAAAAAE"]

def triple_4_4_6_3 (d : ℕ) (hd : 3 ∣ d) : Entry 4 4 :=
  sieveEntry 6 d 3
    (checked_triple 4 4 6 3 triple_4_4_6_3Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
