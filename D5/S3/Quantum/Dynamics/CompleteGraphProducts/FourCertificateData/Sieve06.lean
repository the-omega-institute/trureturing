/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve06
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

private noncomputable def triple_2_4_14_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 13 168 168 [
    "BagqKRIZVqJoCJJeEels5MQy3Z6aAPCWHNZGSkEo5UauRpJtGqzU4mnJgSluguaAKUxK8OsYiYacqIJR3FWeqFxEBy1SUwXxKLpcgVGBAF5iYVxYsGgZWVaFDaIYZloylyTt6Z8xptoScdoADgGiapJaiNHLVerZiQKD2ZhIwWzRnsjWcaYq1SCzQdiySeLJlazlsaqJEJpxBfDd4xCPgS6CwaSkJRWp"]

def triple_2_4_14_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 13
    (checked_triple 2 4 14 13 triple_2_4_14_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 17 168 168 [
    "DViAaATQdIACahCtw5xaH4AdAIW4EOGH6cMJW5VQJH0FMmSiBhE3BFOH2jJOi3p8OLhCUUgiIkOPGTgIhQTEeORDZYjCJdSKgDZYKW70eHwAsYJIBRMrgCsSsngAPvTrAbPGDJImR4YQMHMBQgyzNSgUgFeo3goQDxKgWw1T8aBwhMMBQCYcO1DQcKnKQChGwAawSDZQrxpkCNGYtaNkSIMlzxgcNjqVSFo4keAl7hCqFQNSrAg9MkWh9EmGBCJJIDMIrA8lKhiwkEh1qBfuDq4a"]

def triple_2_4_14_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 17
    (checked_triple 2 4 14 17 triple_2_4_14_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 19 168 168 [
    "S0zEGikZoSnop5apm7UgMmYgSQIrFbwRTuah3y5ApzCuGto4FRsRkRSoCTELGoIElEW8gMJTipELjLAgRUbICKozJQBQRqSPZ89UCmg9gmWDGElYSANEgIxeM0S1USxBCDI4DyUwAhAfjB6EbvwpJDFyhpYBmqkMO3rdOjgC8chgicCsW8xKwoTtkOoKGash4AlC3a5KlFBNKinDokt2gJTBGAyONpRwcQSxUUsXINWNAqwUMS8lQNyCVeglA8Cuns0EtHxNcKpZtSvlY1crUMuE"]

def triple_2_4_14_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 19
    (checked_triple 2 4 14 19 triple_2_4_14_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 23 168 168 [
    "CVoYCL6KQtSgVwC2qFuMih9VVrQJlksiyQPyHqsSgDDWIRZhkAyTBMTBaQVpzl4JRKKstePQr9YVK1FpRGxFjB5RZPyZ8EsHYQmEO7jdoJWNdKvERZjUAFCXpjZoEKDBOWgEtWhHQJJf0RttqBToaEKgYarCiwFWzoAOT0ALcsh07NSOUJVaWmi1YgKTVp0aqBULg1EPBH5FHWTbGikpp2iLQ11kvELygKwgFYih6deuxQeoDnDwMqSAWOCQRGZoX79MHEVJtSa9pMgTLEeIQ64I"]

def triple_2_4_14_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 23
    (checked_triple 2 4 14 23 triple_2_4_14_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 29 168 168 [
    "8TbyS8lO+stDTcpKTomruJdKk3NOOJiHfHrAKjGCViMTTNC01uEiBtuJNDyW4ytZvD+exb1Ruir2UDJWVTV+qIYaWrKkLa5C6BN3FrKdv0E1pk27Vvw3hlGAm8dwDjctNQqshiI2isyhj3gWWijBzdjXJzkp4GigBqkCuyHNiNIJYEiKFIDH6WwoZ4ZgcMHG/Cxu9RKwrDRjoKXYyBMTJgTLzAebkYdUucWmH1vscepTr1qEr52ghWJQGW6TuuTCgc6Aaxo9cNBB1yYhem3SGl8q"]

def triple_2_4_14_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 29
    (checked_triple 2 4 14 29 triple_2_4_14_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 31 168 168 [
    "ImeWQAsststbp94kJ/Z3HFQpOpgqh0bEpbQvQOzub+Ol4MFMv4KeUd5WoTjTn08wenrG5dKPLOb2aftEektUioIC5SC+QOxPZshhossYlqG4JSWb7Re4gQhMNV+Nhk81e9+1M5mvcfFFwjCXfAnukkFYtEMXsJIRxFYpAinl8O9sK1hMkDbFBddhSHlpKYDP7hNIozTYQRFi8TAFwjGkr8AoRG5OxBc7RZ6B1k7i9Rl2Tbpdvp+waSkfKpDEWsnloXv5J9AZu9BhSgQlZhNoRQd8"]

def triple_2_4_14_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 31
    (checked_triple 2 4 14 31 triple_2_4_14_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 37 168 168 [
    "WZNVkTMHdReWGGBBkNZSAIMXTEAJSUIOXfGDDdffQVJXhXJaOJXBKWjSJJHjFiMZiTAeJfUEXNBaIhXCLkTiTCHAUPVfdFVZfjTTSgggjSHcQfQeWcGTgaXNCYHPVNgMkIKATgWcEGBaHWVLacBXOhaWDdLbgEgKiNTHOIJLfYLgCkNXQDOeZZjjCLYBAVNckdATYIGkgKODaWDjSIPYMNeYiHUTdHVeiVURFTeTNFXBKffSdBRfNcQVgMUfbgbkNHIWPGQELLITLYCVhCNUgjPRQjdaWGVSNVEhLEgVOAbKGiIeMFbjPaINYXSHeCYaRENFVjVgUMJPehON"]

def triple_2_4_14_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 37
    (checked_triple 2 4 14 37 triple_2_4_14_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 41 168 168 [
    "CbPQTcbgnfNjJVIjmDJkYOJYlMNlYnIjFTOGcGPELmgoBQOfFhEVaAQALhMAEKNbVkhCbSmHJWZcLoRfJmVmReLNfCDoTBHMcWQRZlMKZAkiALWhcNYFPAoWkMohIlWFlbcHBHnUgSnJFkAhPoNENHgAWbONlHBiZfDDEOObmcLJDacSEUPMXoZMGjXKiNXiIRPIaTGelOcYicAQYEbaKmSoehhHaLeACBfjlSbSeMWSbhglaRXnBTnbNoFbRjUJPKMcAGdnOdVkQaCHhnUoDHGTjPTABHBakBMESdDfnOcKEHEidFPCSXAENVOnORZAeHiOCRUYIFTTniiH"]

def triple_2_4_14_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 41
    (checked_triple 2 4 14 41 triple_2_4_14_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 43 168 168 [
    "AUnNdQXKZMZReLnZZQGTDGIXndgKMQOfLDYYgcSXCqDlQcUjCBgYZmMNKRQDUopmAkQNmoblCRVXUFVCkWfNqobIEEZOedPXSNGLpZjERSMWdfPBafFIYZBeAWOQlfHFKlpNkLBdilaTZWiCJZBWPgSkLkRcKiTaQUCgXhIQBDIRcLoXkTkJaVIkkLfFlfboIcWXTRfPiQgpIZkPFBKpoJWabmDWhOqJIKpljSpTipjiZgRFURnWqaFZlEAOeSXmOZXJYjkbPVdPXONDFLVlGSEWAMRYNqHUPVLcOqjEFlUppkXnGkmcJgaqRJVgObiZQZNdmaMejhqbKFnj"]

def triple_2_4_14_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 43
    (checked_triple 2 4 14 43 triple_2_4_14_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 53 168 168 [
    "vPbbgmTNUrjFbUeXJwZRpbtxPwAGYlLokRdb0vMbGvuuix0eKwcXYFFwyJGzRvFjrNkkHiJ00DHzqFw0uDrliCQkPHHcxIa0daWJcUsjnXVEiODGczxjXoXRCfHehqeMDVFhCuEKjSDCYWHcSErUHrAMukfSNqUuGTDpfFThNX00qePbNUkr0NuHjKDTY0QIXKApdZdYMaZAc0wgnmAcCcIfGKWQbIq0RY0OtDIvMbVoiifeCnl0MCECBMzbeWcEeGGFIb0dOQhstaFtJZdDLvprBKuwJctVGBXyDPQMmFsDFxBkoxsgpqXnszFrXFAvejLsUgreyRZGLYRK"]

def triple_2_4_14_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 53
    (checked_triple 2 4 14 53 triple_2_4_14_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 59 168 168 [
    "l5CThigfWTbyof4cw3kyXxlR2h0J2HfknnDiWmd3LYHgImNozlA0UpuEt1z5bNRFvRqSj1LQFY6pdhET14DcR6Chc1qYIOyfe3004wUMRzkks0cxhlzMeXadHIngV0gseCTClRugeg4pH3ZThUxsm6ksdU5Ts6W0c3vuFUzNtE3V0y24PVFSm4GDWIuSNUsZK0Opn1wdaWrstZLs2F5Bc6HP31BixSTnXZiB4rwxZ6FHpKZPniRAaqU5PLskRiwhmnWsINUo3BHPVyRroPG1eTulK0u4GxIQF2ucw1p4d5qznRYexEXWaCRUNxFloeplPxBUlewhtCGkbxEX"]

def triple_2_4_14_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 59
    (checked_triple 2 4 14 59 triple_2_4_14_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 61 168 168 [
    "Ud1840MS5kEoEPGVTVXSbX7ZoNaJU3JDglTIW2tMELBhs1iUGGPJVjw7q2gdCPaXnAeqN4Pe1sjXzlCLVcNjgALtgA3Xwd40CMHjJGbuNNWr7kNaY1rnllHjoaq80j0PfbNyV1gWcagWFQLz5ycZeegRMRzPEa05PuPrucufWDQCKSlZIy1q1fxTXTPZHPELqjJrCSO7RXkih1Q8lojhT2XKbndSzE7m8D4OlNt7G3fDt3NSVzEir4KynxNDJi4tfPgZuoMoqt4yEcsZyMOUe5PBd7q8vmh3KRLwveZmTrPgjy8ggPeUc1ZFCkvSuutW3WFX7wjCXmXJmvmP"]

def triple_2_4_14_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 61
    (checked_triple 2 4 14 61 triple_2_4_14_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 67 168 168 [
    "A0MxgBcxqYqVoWDKhDAuexAuimDSOstRQJDe+44giRCpc4WnPdgRoyDEFSB7hNaJc5SEOggOFMYlbnsRhGgGNgIcmJKeQo5VFZI8EhEMOtONBQhHku1azuevskrgHAtwsJIlM4UwpzCW0yQriKcJABEzNH+MozjkarwpiSkab6QAkqV6mwxkrQ1YwCgOASmBkxlQBe052NLkyojVAW94ZBgFGkMAzzJfn004HPJBh9wDtXzgdrFQd1MRKmqfTgMTBlR7QE4TqCG49KxAKwsk51AaK4dSwLb4204VIAGEFsgoT4OJQRHNOW5qRrfviww1EV9GZCElU02R6CjMQACS1BFIiUBgMebAij0tJjK4KXmDUmEcmLGmwUDGrIH61CgJA6QMqnlI"]

def triple_2_4_14_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 67
    (checked_triple 2 4 14 67 triple_2_4_14_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 71 168 168 [
    "M4J0UEQfIsxnRfOMBiogXx2Qj3BQ5GIamEeCDax1QHIi9SlKQ/QM7mod1GtrUmS4iZj1uFTSgIBrE9I6JoqcLMuRnDATIaSApHY05SxIV/mQ8jNJdOAsjOeZOAkwLJ4UhyiNcKOE5TgH88ATjNEgA0rkFGtACR0liBg1IhiT3KNTGlViG24QrDmK+4CoRusUgEldwsoQYpDJ+FRiAJrEewwQYsiYySuDcCOAlOheE4BomNSSQ7iAieGCKHFdPyJ8FNRcEMaQnXOSMkGxSu2RTGrKRUEM0IfTsYaiPOLGUbjHMCMMknwJkeJqRkaDtRISqWUYsajLiYMAMlDS94owWuBdOs6BhItGYqQnS3G15jQIIiowVPH2E0BUDQ0CwBzNJw4FqWPD"]

def triple_2_4_14_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 71
    (checked_triple 2 4 14 71 triple_2_4_14_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 73 168 168 [
    "CHYg0ocdSoCFIfRghkYiY1OM5zhBPMQ0RkPAiFpwtavGUryocSkV0ouTDB9YgAcwOeBQhTcU5JVDEbygK2sDS0oLzsOACEhyMiSwJ44QB1OCKyHZDUwg3OiLaBI2HchsQYhiZkCMyYBeNEIZ2HII3gZERHvGN8FyTH/xgYRLQugQAONdiVzyBad09ywQHZutamKbPG2LwAQPu5TYCLnkJQxNYo2Naxuhr6po1Qkxk1ymQCeqpTAidpE2qTJUi8RwnnHdsk7zPNxQ0xoFN1YNASnbTEd4DvWFQpDRQk/6ApyQDBMcI0JdVIxKwsKhIUIEAdJah4hpbdIOI3qHNyQhXAHsEEhQDkHCxh4Bir2N8kAfBzUEZLeWYowXoXWY1w4AhYS8YBNX"]

def triple_2_4_14_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 73
    (checked_triple 2 4 14 73 triple_2_4_14_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 79 168 168 [
    "tU8gRsCbKCDTlaK79J0KnGDoywBTsqVAiDLemcQxIYXQE7YmLlC8YJTlHbJDVPCJlx7DzUiEAD4LU3WMpxFjOeUbRzBIJ2LIoKkm1kglVXYKiTgctQaEjpk/aiKwEiDrZCxgMIbiryGZ/ep62yYDRIaIrmc2kKDFEC0owoJNpkYRZGGBn1jWQZdw0qTMCwshCFMBF3F7GviZo47TJaKIFpBSBSaqcYwBGpV8VHlmQu50uLOddLVMNnwMihKDI8lT5KNJOewVSCAwMjyJMObJKUhR+YaARRTBKFg4oOoypixvdqix7wxPZwcJICXbI9JVwA7GORgTQM0psjOch4w63vhHdxwzFPj8MUgHSvIqkFPhTMSU1mkHcko2BbZGGJzjm3otb3Nn"]

def triple_2_4_14_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 79
    (checked_triple 2 4 14 79 triple_2_4_14_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 83 168 168 [
    "mgVsgpdbiqCxHIIJZxoSUEPSQXpNDw0EiFZfem64ifDthwSzXhaV0TDM2iWogEYkgggJrX22p4lGb0Q0xJKA9Ma4Wile2AR5OPJRVEUMQ0sRIJJQdAFCDtnSTKMyGiQtEilKBGTcM2xPRLN4HxJVKRLmyPYakCqMfSQli4nnPJEZ4Ak6u0DGqkqUGYxtlGN8YmOfIMyJ5BYdIIdYlZWWcSjkBewsUWiONHxYWNUNP+oEJYe0oRHuFMaBsjIAIaYqXgeIXqMTRdxOk5YRoHVWRJhEOjMaxPe5SyQ3zRAEqxJLZPwshXLlPx5AoHJQXMqmLScEgsS0TLt1YJveEY8I0GoHbABxrSr2gIWSKxUVJmGBCiGCBqX28sY3vC+clikDCwgKCiNa"]

def triple_2_4_14_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 83
    (checked_triple 2 4 14 83 triple_2_4_14_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 89 168 168 [
    "6s8E2INHnyzXnMokBVCnjyoKVnQGRBI53pC2UwEUUYJwM1IIdTskZ0CkNoeAZhfbO1hluYSXmKI0LgeerkyaycEiyIcawe03haaKd5AIVLesLiDp1WcIWsr9yVF7EZN0hrxFQCZosjNUuexCEkDYhScWge0eiTzOnhYOiyyMCSgJQBXqeEIgTD100QHvXL14IlrX/aRR6kSkYoz2nTJcKpWISOV4wnrgQAUjmLoVuBUB2IJ4pczKUX9BRQLbQJgSjQWlso6GScFh9iWPPMIJ6F1R5SqBGTVGNqhQGHkk4KXsJeSxIDAk4+xBYjNEgQ1QASFRN9a0RSr4IWRGHHSBrUViuNpVOkio9qRHBKTs55BQYR1klKhELxilMrSYai3uKHYKFjwK"]

def triple_2_4_14_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 89
    (checked_triple 2 4 14 89 triple_2_4_14_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_97Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 97 168 168 [
    "B5tlIUdHFV7ZHmCxRY7igKDcixQFTYOpJhlNSqsqmQCCIlBIC5CCFntbV7ob4wZHlQl73uX3xwJqUBjNZxuUTSWSGXjCwewZsNjg1tmSeSMlQUIPvOAMxpshegI5IeLgpArXH0Cpy0CE7aCapFh8usDDyW2WW6lhIAva6QKHP+CZAiIwsKzzrrUtAC6sBcV2xx0TBVyQnIn06gl0JV+kmlxSgu+OJJvm7UtD1lvfHGZKtsLNugHvdAxeFSUoZwg1EnVxgFh2mEj8ZKHlqJN2F30F/aF4LqBXrAC3vtOgEKwopLicTlSFVjCWQ1uwEdEEBhbUl4Vsduc8ijirb2ACwJvR2YQR3EYckRgGbzY5sFHtpCk9VXUJthUamC3sGN3lXz4JS7hO"]

def triple_2_4_14_97 (d : ℕ) (hd : 97 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 97
    (checked_triple 2 4 14 97 triple_2_4_14_97Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_101Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 101 168 168 [
    "eupRxkmI3BaxBie1Q6piNiTEmQKBH0ML54eOEJpwhHy4sLCtkVu4Icxb7A9kjGUHAWLqsZHQSqbqnC9+tGZEcx2jZ0WAyQNAmoHkgKk1LBipCYrxxy8oG3xD7YobAEiW+FkNQqy+YkkIHXSYRzjqcVjjHt54q9qvQCLuYoJXAI6NHRE9oWjy4EJMCooQeYAP7V4vq4GL6PY6oW65VhOi1hV0XGmio7kwXjRGnVfG9q1agSLDgTcmaQUFKATcU3VZsuZXR17XThAcYdIrmDrNg6rvAFNeYCnXEF9GQxMSUTqHRvowC71O1Q6tLIUeaiD0mYf0Ad1rdAqasxRnTrsjTwROvGCnVMYdAVAloAV0KiUnAGazywwU2hZbAXuECACxjZrlZjgB"]

def triple_2_4_14_101 (d : ℕ) (hd : 101 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 101
    (checked_triple 2 4 14 101 triple_2_4_14_101Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_103Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 103 168 168 [
    "rsqzU3CHF2rKZlSXqjCMLjfYpW0NQDA8RYRGyU5jRp1cZFMBqkn4S2mCaXuAZra02qCzwuW26EWTZaYKz2QOPakAh4GTqMlCmVBtksFMZRGVCqJadIRDmxoY/wy1EQPnkNQ5v4yERYUEavFSQnytMDTyWuGX9Q5EItyU+XCrxArqTPfZv1wpDn84kN1xKI2J51QVSEpdDluAVSlkBdqwp93hdISujMrYuK7MpLABJUuy2r+m6aDzXTxmRSwQ5k6E1JNY/+rnkOi7FN6POPbdCh4OSnasbKtr86170Pb3mpkwxNiNOhjgRV1sBRIG0KTMPZOqQbQosJUSLpniQsWxmsnr2QayXxkmRzCvTgjGgyLebuJtUFkHw0CIYgJze4DkUjt4ljEp"]

def triple_2_4_14_103 (d : ℕ) (hd : 103 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 103
    (checked_triple 2 4 14 103 triple_2_4_14_103Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_107Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 107 168 168 [
    "i4o4iCsfIcasuhkGICjjPpEZg0TcGlO5gHLvIo0EmQxUZtGW0ECOAH5TM9QNhJnrcG+Vaj2IPycjlLV+xLp0ym2V9hDyeqdjTivIoDoUMRqkVYaZKmMORWf0UHIJXuLQa22ulobZpWEFDWyBAD1uMelFNSbhCbMPdsUfVyPVNZR6G3XHeJ2KnDCwBqTjZLc4S6Qjomdt3VTtG3BiYojKfa3zWZO9dEOzKlVsrEdQPoBgqMDvhxWgyG/2qKQAhdJx5pzukY0LWjdsdG7wHnKWMREXpKOzTa0o24ItMQb4l1RRlZRd8yNSAlmO7TpwAV60MIFXShlHanf0oEsol+R+F3QFeyQkhFVW4VCkatioQsFrPqmVTPPy8oDYXZqfu90LOwITVIFk"]

def triple_2_4_14_107 (d : ℕ) (hd : 107 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 107
    (checked_triple 2 4 14 107 triple_2_4_14_107Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_109Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 109 168 168 [
    "RW61hWifLNcIMXITvZizzOWX8BbimiWiz6gghd4aAGYZ1KCqMMylDksRVQPQlPKZGXUBzCAL9gqCzEQK01FmidMuggEpSMOFYfeuYdAPN88IDEbnTqhIdWZpE76zsPmH4TSIIQV+452KMaSuLqgSvwQTUOyacMG5T2UI+64aFz5zlypLzkcFM1iFDSToj+ky4FFpMJ6JqJpcGRlajIKRc7oPGRJA9pAphwNqWLDWF6bsNXlh2CAxlW5ooovXiHP284yrN/Qz1MW9l1y1aqYx85EUOEQo0WeqVXIyX0IIRSDFnRsdO7Tms6hzkmYU1IOhKzBiem23b6qGLJIZEHnJUtgHQxtqLGIUEdwRpmbybRBOU040KyGRUJJUVc841FspJOJe+zYi"]

def triple_2_4_14_109 (d : ℕ) (hd : 109 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 109
    (checked_triple 2 4 14 109 triple_2_4_14_109Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_113Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 113 168 168 [
    "Zol8M2bYSEKsAkUdfR25vPESwouTWzBpmAgjvYRQLgFpyDczl4ikShPWVkhMySzBoYBCLaqTgibBbFQgqlYtGQioZAUnGvjKQjmgNmgjmeIZKctRr9ZTJjWcoGTSyaszwm74wQDdVqFa+yYZG4CHDQebgvZnc0U2PWS+6hn3pz4ZYDevefg54ocZWwhYL4ctwmrkATAlisBB/+CUbp6MMsBFST9m2q7R2gH9QiBLXjTAKfFTIu6SsWSfkmKyssc8n0UyGfOBcUGgpBmYNekOOVSwcaEqC7MbTeZQWZPdghbYctbz2pxtZrxApYdWcDZVByH8qGLRyJtSm3QHfRTqDyIHwo6avLuL2czlvj6GKm4AEYJ+isphCUb5BIDXaTNQzV1OzqWK"]

def triple_2_4_14_113 (d : ℕ) (hd : 113 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 113
    (checked_triple 2 4 14 113 triple_2_4_14_113Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_127Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 127 168 168 [
    "Sz8SOPFD1PanIpnzoJ2HcFxJn3XUCnRqSzt1e7B5w6/OKITPjgWHl9eX4nacsdgOpETzqqryHaZCUEGbj/WoZ+Kwt4nC6IOZYZo9PWaK2PRHbTJxu6yxdIkgQw4e3QTvwgBfMC7LifrsCKw4I5hdRTmP0axzJuUx2DPDeFlOQ9ovRvODNXMoehe4KRnbFMdNtN0HbbGSzh14VkLxOtwausTwH0fo5AwX6zcrqmxXpG1oaUzHIfQZHWF/lY8g9Mw1ZOSgCJX8GMz0wI1U+f7OPSZ8hUdcd5m63V6RS5HLEh4iJ0lGiKfKJDhF3uGViDCv6WZK8NcTh+BSCkvK802bwkvMcs2T6v1btZLc7u38UV9YXhLMXoYeY25jQvwjaXMS9ZRbJxVc"]

def triple_2_4_14_127 (d : ℕ) (hd : 127 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 127
    (checked_triple 2 4 14 127 triple_2_4_14_127Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_131Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 131 168 168 [
    "7EYVFEyCCWFHhVSc/p1YEglGm4VbwczUcBCaUJgP6AFTXR0RTR3V6hzdOIXJe9nS/wDZRtBWJwQcmIEU8UDAU8FavN1HPlSZ4FkBdo2LLBmOLwCagVjfd9TM3snGAdwTKUiaIRGPx42UbIHKl8getQCSlg1TBlwfsFDaLIhSRwhg0skcFJAD3U2f0UzNaRTNIYQINcWg2RBSqRVYiUDL8pGSlNUGKp3YOQAX5FUbCw1SElDJIIFQ7Z1T3oELjUBYONkNeZxDEJVbsIoKzNyRaNSOkJhYlZHA10WXbFiQo9leAVmduhANzcQZdI2Nu8GMqA4YAxhccoSYmERbFcwdKcST3Mhd1I4YToUPIpDW3UWV4tHECABCQRCL99COkAoIxciQQ9TRKMFZbg0QGc0XphCTgdgJWl2J/BYM74QAIl3XOlVEydSbF50XPASNeZEE"]

def triple_2_4_14_131 (d : ℕ) (hd : 131 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 131
    (checked_triple 2 4 14 131 triple_2_4_14_131Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_137Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 137 168 168 [
    "P0ih8UFGfhUBJ1Fi4ZGTkRBEZFxcVQlAWdhG5ERWnlhNRYFNohWL2l0UbpGOeAQDIeDiwUHBWBDaKYSL98TKhpxY3kyCAOSeQ9Ue5UmEBe3E1UgJxs3AL0AYLlyRaAFIbU4cNYhKxgRYTAAPIQDdRgnCvAyVt9mRjdzE7NnI3tgSAhDZEAAOGaAZG2gL1VQXFEUV1g1IaQxZM5SC3h0DB+0D0kDJFmAJs9iBRgWWUJ4fAilAiYkeKFWagdGLfpWhmtVVXsSNQlHZHU4EuAjVqszb+kkUNczKRc4dP0AcmIgXicmcvpmEep1RU0US+1EQ9dVAOdVgE1lYJAWCeECNxsnTIsjMEkFdyMEOTRzfVtGX+RgYSF0QYpGYfd0EB1zBrxUVbI3O3gkUow3TN9AG/FyUPJmcKIkFCRiGq01M89XEjJHQJUWPE0RPvhydCA0d"]

def triple_2_4_14_137 (d : ℕ) (hd : 137 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 137
    (checked_triple 2 4 14 137 triple_2_4_14_137Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_139Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 139 168 168 [
    "nNoV5giac80hJFHYkUSbIF3hXAUd0ZRP7cDUbEoFSFyUENCIKFmMKV3VOxCEDaTDywAIGRmPNkGIoZQCiR3G5kVMjQBPV9iQAZTEJBgE091NPd3e7BoCR1BcuBzHjwGbLQwOHMWUzR3HYJmhPRBVRRmIFEkVRhyOJ0mDl50BB2UI1IWSQ4EdKc1g2AFM7ZSDBejMAexSLxUfKdFfBcWFC+geM43HyAROJBhaZsjQThHCESjVDFEPGSDCdtALu8VEV0hdVlxfws3WHCWJHYEBYcyXnlCSg40hLliIFRndgpmXfgmIrZmSGcgXyA3P1sFctllbSBUgAFIZqITQn9RQYUnXrw3EGBxUtoEK/lignJAfRZ0H/BShABDdIoUf4ZFFYpFRfZVAcBhNH8GGHMVX5ljNAGxcIg3PFoicLpDIgU2BmpRTFJxOK5jTFykNyNYK"]

def triple_2_4_14_139 (d : ℕ) (hd : 139 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 139
    (checked_triple 2 4 14 139 triple_2_4_14_139Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_149Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 149 168 168 [
    "nxUOHEHTA11J1QXXqkEIHCZSE4IKllEMmsHfjRhctgzL6EmBBBxZdFGOq8gPTelb3VAdg1QGL2jamtyi8EVOEclhL6HkKw3jrN1BTgmMO9GHNOVZmhhai8xiUC0MShBPRITTVcjRSFZSecVMDd1CwlFk0oWMaNCXJsmZ/wGAm5AIfYzE2cmgugHD/ciA64gQ7pSR1JiRJySYHyIiadzdyASWn0SE9U1CdJ5IHikkVA3RrIEcBNQVcowAN6QRgNQNJRjMkBJQBmgMbI5PMYzSmU1KWpRLKwmahxwEyxRI2ZTJvNjOMcEUHCES8s0hHG3iHFlkQt1ThxVIydDJOZwD4gzZxNQiykheH82VzZDZ5MzeagRe9k0SEWgSyAWCIOzIotlVXtyhZFoSyx1cFA3eWo2NAKEl45IdNAIKQQocG8nGH8UUo9yD8VoH3QjQsASR"]

def triple_2_4_14_149 (d : ℕ) (hd : 149 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 149
    (checked_triple 2 4 14 149 triple_2_4_14_149Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_151Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 151 168 168 [
    "LWxkMoVjyUIFVeFjJplRLIwVbU0NakUEWUVcLWwQYV5RJV0hLQ0XJS1fJIkUYh1dEiRB9ZlBsklPFFnhJ42jWEDjSxCOEizkoNzkL9Bc9JAMFymM0ViQFKxDYNyjHSlCutyYx0mKEVliHAzTwgBhbl2WBt0WIpFcwViDpVQWuohYUqmP/AkAmoSWP5Ya21kgP9AM2IpPB2UjX4yTitmbtJxSNOUPSsQGZ0GC/pHFzQybEAoFFo3CBOJgh1QKjVQdrRITYYCVOumZtMHaxchQIBZjE4ngQJhWJeAO21oW3tWXGNmc24HTzNhK3EzHB8Eead2V88icU6xVQSzL+AyhOolWOplF5gIX3YSQhQVXUx4WxMRiEUYfEiYIVlBYqUnCadnek9jNXIUMhkjT+sCjwgSMvk2FcViVkQ0f85EeLUSBABIJmZBYV4oJFoSLOa0P"]

def triple_2_4_14_151 (d : ℕ) (hd : 151 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 151
    (checked_triple 2 4 14 151 triple_2_4_14_151Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_157Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 157 168 168 [
    "FdRdTQWOTCoNANVHbFUj5EGDb1nUKRFdF2lZwJYdwt5baoEUn8Ik5Nxl7IhbC1YhQ2gjAQYP6NDGWOWQHhym/d3jUhzAcIwffNER/MiEZxUHBe1cASTk0ABGcFYAcEogiYyDH9Wc8slQwoXBw10OBtIaFmYPDR1VYSRPkgYjtg1AW8jE4UjhORzBKuWXMtQTXhVD2E5X19HFE5Hl3UziWk4T3t3arkVXU8GU3J3KUoTMdQ5YEuBIrgXhECklJIpUwAobaxVkdVlBiETcUYFCxVkQnJDFGu4ER2YY3IQe0dYGTKzDH1ScDAJRayEWGWlhNkDRZiygswTIpRiHTNEc9kZj+FAawUUTB1BG08QUS1GGCgDkh83MYwXQv0Xdw8iFFVFCt1GTZgGhq0RDtNINUFldUYHI3lEKjEHSCawHU8wk751UzQTCSqwJTERG5ICI"]

def triple_2_4_14_157 (d : ℕ) (hd : 157 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 157
    (checked_triple 2 4 14 157 triple_2_4_14_157Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_163Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 163 168 168 [
    "eKmW+BYVpk1JGFQcm1oJEK2YJN4kFx3QBc4dTujnKqCNl9WFqopa5kVLT8You9XL7YwOSeyUXUzb/10etsxQu0Fot83KFG0BtRIfZcYOSVkYixWYBQSPsJFKiYIopcxmpc4fgw3fhJ5CfyFhJs0ENCITyVhkjN0bBxZU1cZO61jZ3hBgVI4T5pJdXG2lTFjWiswhGADgCyAMxI6j+smHFISF0EQVStpLLIokKZEnRRZVXEKZ6xyV+IIgRAEIZ4UHhiDWgE0aQAEJud2WWBkbWJUoIGQZkomJQUoU5JFPtclU0ZnFaCoYZeSkQxDe+QkajxhaQAFAydGdTapOcQyjoVHdPAInHJqhgqSMQOhKyclHaNmifUDI2sRJLMlDEspHhJDCDZjZl9xCBKBapdnXWgAGh+kBokjdSykDgu4Yi15i5IlCEyBlPJ5RJG1J6RAj"]

def triple_2_4_14_163 (d : ℕ) (hd : 163 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 163
    (checked_triple 2 4 14 163 triple_2_4_14_163Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_167Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 167 168 168 [
    "gg0TsQzNe6XeSojoXF0ndeDN9ozNzA6k71jgcUHkEU3YpUFAjpolOQJC5ZTgHgXREBHp7Ilk383X8w0TjIgmJglYVyjGe54Cbx4bc5FmbKCUBYobYuojAowBIU5OEgXeRuzDaxGAmYiFnY5Id0ykKVxHDmjb8ZZnyUIS7MyAgsBhC8pX70naOq1ajWwUVdWbIpRKvIBLWhIpC+QD/12cHsSnlggkyhmmodRCP9TOSIFXDOjCgWCEUkzPtMTOB5AKY1iSvtIXKs1XgECpZmJifihO8N2FwFxgfMUYOcnHkOYa5UZbd4XZ/BChFCmIIxCoeCFRnVamKCCJswJohUVgLsiBf1SCUJikLdzDc45D0ZaZqB1FHhIiIohdAkxGdMqWg2jMX8TLmOVPsd3fhtwloVGkqRkKpASHDq5P84Zk8NWVmxUTU0hGQ5TBBNqXuNnW"]

def triple_2_4_14_167 (d : ℕ) (hd : 167 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 167
    (checked_triple 2 4 14 167 triple_2_4_14_167Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_173Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 173 168 168 [
    "op6nbGDjnFVOZo1VEK4XdijIehilgpUpamyTdSyHEmyYqxlm184TQwZGxo6Jwp3JtMpO1MlYvQCcfAkgvgQgeqHVYEKofoDCz9xUedjNfRCdCkiPmphWs+Ud9xjL1RDShRiYj+YkUtjAkFQNn9QO68xghi1kY4HBO2kh/RWN8YxSRATlqSZkbB1Fa8QedkmqbGohLwkHG8mIx9XXsKFYjNDbZkTL2E3GLaAHkskQMuwO7ZKrSZFng0Tae2lLamBEms1Dg8xeKOafdBGPMUYALmhepYELfiEbnhjgFklZzwwIn65gfJmcoF0jSeZmlBFPPOJH1EwPx5WiDkEeqmSWoNJghJydV2EIfNXRAUqCPF0obwoEsCRlFJgUwJkQFKSEF4EcG2JAhJFMgi0bLKyJiVQgkpmGIJCWJYhaRdonq+BnecBKXRYfl0zdKpDQS6RS"]

def triple_2_4_14_173 (d : ℕ) (hd : 173 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 173
    (checked_triple 2 4 14 173 triple_2_4_14_173Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_179Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 179 168 168 [
    "Bs4rWhpCgd2XW+IJnIHbrKQJ2EIkMU4WpASgEpVivuCkmK5XJtmidETbU+BN816PGyJOLqUHbsAB8VIH+pHbIK4ruhYfkYlZYcjl+9YpKOZFwWVCYZVTf21IL4kjy86aKQqD4NZoXVErpcwnr5grDuEfNuoNedyQ6RAKmSBB2s5PMwVmOVnBY5HaGtWeBMCaXsZdI1KlyWqWi8hjXGWc8ZXOmc5Mdl6WyCFCHYznmiJq6g0alJojQ8aaHRmRbyFshNHZr4aQYsmsliicLE1LcimKnW5QNqpSlUBg7JEI3kXY6UTOdUzfsGRWkYTOlGINatRPyGUsWumNDOhZhaFCOUCQp5oPDikSK8XLyZTVdGGiu+nSwJbMntVMIoRVlipswJpnSBFIEopHbNUiPh1IrdaKG+XHZh0fOxwHPOQaadghiqEbOkSI1hXPg6AQrUAL"]

def triple_2_4_14_179 (d : ℕ) (hd : 179 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 179
    (checked_triple 2 4 14 179 triple_2_4_14_179Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_181Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 181 168 168 [
    "5A1eFJ3JX+0JeV6CJhQJPkji9JGn9hpOVoWgIiZcRogMZ0Yjc9hn4ERqT26irkyLT2SOIQHmqMHcU22mwYTmdAmeINUSEy3Et2lLI8gMYwUljS3o3BopOh5EzFTa0ATQeczcR5wIRkkSImKcomCkPeHpGMARWsDA6xIMJETMOELJ4dxfkGDocYlA5M1oNUZpBwBHNoROc+wjwyYT3kVc0dkbNxEoVt6DEVBdrY4Z8cxZuCynjU6aXOkVwZqMwpTQLaJaatgsRIEqcOhfWkmbZQSrllYJW5YOeRmW18krB4DoYtzpB2wGgFrgT+qg2EoWVO2ZPkjWrmyn5kFaE9Sm+AyQF+HgppZZ1M6EhIFTq9UMq04CPuGnRAzhQ6ZprYDnSiKhlxRPF+UJdswjqCrs+UHV0AUCUBBCad6pUhqPnN1Ed9GN/4iI7djf08YZwUwU"]

def triple_2_4_14_181 (d : ℕ) (hd : 181 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 181
    (checked_triple 2 4 14 181 triple_2_4_14_181Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_191Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 191 168 168 [
    "tRRKAhYeX4JEmYIjgVBrGc4SkFZshmJfJmymYQrdXW4V6SautozVld0FDU7sgdAFBQ4DIlmcDljhdwxOzqlFd25rUOYflZAknC5k7q7TftDaY1gMkKBPAwzUQlBX1OWqBNkU2VIevtEBvYDmeRqfRCmS4wKTMhghp11RR8atRuov24rutFzS/RDciuGfo0xIOCaA0yDjMJpLRShMg26aqxjtKlAoxpocleZb/4GjRK0nzJnZ+WpJzCXK2yFH8wkhs1GSP+pQrNjLjlJklInNC8SPGtbOR9Jk4UZe3ywDG1UsM1ii8QVJZqGnbcjNjYpsy0zUaQ0rD24pC9oEwUxMRAWB0SwRD2BaohXkESrd1aycctDTJe1E+hyQFx0WoImgn1LiqYjlrwUQSyQDl5DhpYYO5wZgrGlT492XlFaeZaHqXUrpvlgKKGKZau1bnonh"]

def triple_2_4_14_191 (d : ℕ) (hd : 191 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 191
    (checked_triple 2 4 14 191 triple_2_4_14_191Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_193Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 193 168 168 [
    "xKVrNpDSmYEoJN4JONlZAOTNPIprciDcqlIB/cLQSw1PaFYo+aHkm61b2yjO4aZVh23NdNSNFZ0BFqKhGNzOzVaneAJKICXC34aTw0AuQumGEOZPxAhtFEFRYCwbHa6P8NwBiIDdQFjCVFDwERnHj40GWqyhLhRjMxkENmAdStmVFJBnQpomHZUC1m1q5UxNnSLfzQ3alO6XRYXvs4nHLFRJkxqoOSBgh0BKn0UM1VjQvw3clshtCu1Vj6lJKFlouCXuDR1escFHvlqqKOTmb9UGAwoQArhErW2iZ0ySWJit15jV+lDl1Q6OJkaepG5mHe0Dz00TVujA1OAd/ZnuISTOa9QpEgCS242gwKSRoohVjdhWJOkm7wQrnlDuda7iOVEn9uLmNdSA8WhvqG6Fo8XKaQ7CEZVRNc2gHd4KO8QMYZoArKos7glTPuGc6dbg"]

def triple_2_4_14_193 (d : ℕ) (hd : 193 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 193
    (checked_triple 2 4 14 193 triple_2_4_14_193Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_197Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 197 168 168 [
    "+GxCO0QD/UTendKmbUVpSplCDUxaZoDVhq7ohlZFFaBFMAWAHAKWBvQGMk7CtQJaxqVp+I0Kw15g42ZMsAqimR6kMBpASWEHTO3BvkQYK5GmEOSIKZBt6ESj6FYPC1HLp45QwAQUPlESL0xUeB5Lit1PxRAC4q1nQaLkNyRsdKROx6SiWUQLBhBCeEGlnJ3fLSBgZNMCT83HkNMQVimeq5roEnSrjqqEPM6rpu6qHtFm8yjWPuBQhERs/uJtTGVHIZBRDQ3VUFWa5NJtdhTj8OEBopFDDZlZolESEuhqPA4OasqBL2aa+9Fib57HyVCS/eQpCWwI4KTXCqzHu04shEGr3lboNi5nYQob2MzkLBgJDN8UkEJHVwrk2o6MGc1q7JHkbGhbScjFyNGiz2zSrF6nbS0evw4Idsbh2EQwZNyUTGQpYEJiQaGdj5EDRAHv"]

def triple_2_4_14_197 (d : ℕ) (hd : 197 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 197
    (checked_triple 2 4 14 197 triple_2_4_14_197Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_199Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 199 168 168 [
    "HEWE8AMkTQJooWYE+G1dogCWrVFw5h4vjdor6YxmOMEHVaxGaUnP0OYhsJMVs2QSE7ptkxbUfShii5WoDhTwSKCvyF8oaAzN753cgg1db5Cq9NwsLljkTiiuqaRdmMkU0lls1+kn12XJz6BVyVQbFNWVSGjcLljG6yIIB7Rw/5xEuEBJmcKPKW7YaBQl/c6CW6xcYJ2f74mkKdGbju7hdlbn3WDI+QIl6WQpP5gbhamT+QYpSUCo3d3F42hDc6HEBAoMT9nYnhxq59klolFjpy6BoFjRk94bH+BM6qHRxhDQmdGY0dWagEFoiWlifAqZHKGnxWQuVJUvx07TRSVwtdaJKQEn4RFOi+SPzhYiPYjTuhYIS1QvtNHrmwqBuNzwFkzKxNYTL2lNkuxSm2am3mCcXRZGEBhX8hrKbaJJGBpfiCTkSYAI1cQFIk0toWYf"]

def triple_2_4_14_199 (d : ℕ) (hd : 199 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 199
    (checked_triple 2 4 14 199 triple_2_4_14_199Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_211Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 211 168 168 [
    "YyyKrBcycIxUBTLeLRqP+BAQQTnZh1Kl6MSEFPlwsoi0iYrU19rMn0jLxGVj0CTYNMWTbtjoOs3eZxBhbcQx1x0pNhUaJPFwJKhTTFQhf+peKi0OUllF69mEuRjir8VMZZFbSk5Xz+mC2M8GmsACb1SEGxsf8mnRTgUcLScGWhUdAenUQxbkqIZvQhKHZdqWSlZwbKQetYqJOnWyswlyBPRRQF5Q9t7G3tXfQbCFb+aLk4jt941VqCwUG47BRwkff1YscYURimnT32puDBHGLBAYfILjR8nu1CUHx8nYR+CVz2KVsFkSPVZdRE2MYdclkolHwamKbypxH2iY5tZTwEqnsFXpMoEYeFJr/OwXU0JysOgvJN1bIN8bJPLl0qZbiVlXKfJW+U6WcUCm+qbc81MiTqZx9Yhpq2RCcIdLTBIwsVTB9WqbJA2RrGCSrwAX"]

def triple_2_4_14_211 (d : ℕ) (hd : 211 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 211
    (checked_triple 2 4 14 211 triple_2_4_14_211Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_223Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 223 168 168 [
    "v15DEADttmsoX5COePkRoc0xJoTKX48t8czyF0SPVfJFOUkD6AkLr+ziRHBl3oqb1GGGQZSCcMhdxw1J4kCSCokkNzwwBs5GMLbBpBLseM1FGNXLG52iNWVgK9Kqp4AyQkSUlMoWxOxh4m5mU3MiYvgrhaEHWXkLI+GPAdEM4Z1uchZZVGjKmZBpv1xTE2YNg1mGROVxW6XNIUWeZkxZZ0TPux1L0o1QCQYwX/nVkxiexM4bCk1UPGFMNvWjxKCUnFHKVfoj3Co1Q6DPAGsqnV2eC3RWRbU2WCcIn+Xj3MVGpJ4xV8nuiYpw2YYALrkt1yrmi2FjuaQn1JqgVnXCm86DSiMcKqzjPkVJ2xSLOakJlRcUCV0B1w5kvV3h4OsFP4BeeF4zp40KKvhViRZWpQSwSSKSdmSVvmj0nYUDUCaVb3zMjNGPjFVUoGLWFLrT"]

def triple_2_4_14_223 (d : ℕ) (hd : 223 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 223
    (checked_triple 2 4 14 223 triple_2_4_14_223Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_227Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 227 168 168 [
    "9uQNuSYAmQ6vBvHiqsAO5d6FIH9U3NpfAjmPkSN3ttM4CbILKjcdjILkSpBnMDojWTW38+Dcm4KoW17mb7k3UskdnBMRVPqiUW0jsoFn9tDRYEIiacgzGUzOuQMBNmZQn6WLXjNdY9JNRm5DeNrFQfW1z6zgfh6aLgxgB1BImliYJ5ZCB6Kab0mv4lqOVncJlNEBCR9jNRIX60W3IBRy1CNY/yBGDxCFN1ceq5b4X6HSEBttP28cUjXt2QSPYDqyGNxZ+ZbxYEyn+ICpC7rtD1peCF5m1+0Di7ELZF9G0AzkHBFvUqCMRioqzaTu7QCQLPlsdRlh24tSgigviz6kzoMeB9Hbhw3BbEYqCZJkZ8SylVrfNRb286iZjhmBboExdNYfV/rK6c1Fdp3PekwiAO1xTHjxH0wX/AV4CnnKLFatGvzA/udDXs3sSU91Q1c2"]

def triple_2_4_14_227 (d : ℕ) (hd : 227 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 227
    (checked_triple 2 4 14 227 triple_2_4_14_227Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_229Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 229 168 168 [
    "clcRudhKQHwwXr1UE70ESrwljQ1lTg8zN3JWZPVahIcwuyLqvt9fOx7adBl42MzCOOIJ7wSmwBOrdOZeP9yr9klTuAgbWR1zW58zuMlN8u2YAjXBfZ1jBGepjLK3cMKARbss41YU0o9GQ6QBTEwPkwptXZdDeRGCwWHKFh2YjMkSpIDn+4hXGTMPakRBo4g21ijJk/dyZYnVEdaVV5CC9YdPKwjbsESNugzWJcbkqMORcEzPCl0vmENnf2Dn/qDLwAZNYk5g0hV0raqdPyUSHbdoEH5wMjNZyZz3hAZUw2CvP7kEDRYbKGsx5hNeOBYANnbPycV3o9WPecNryelHa4ICK2VCZFzt7F8kHjxlVTwhztXJ0BrnIMGM4xF2jqtQHyRBGLShjYKMMSN136Cw+ygDUsJcR7NeYks0zNgDmpquD/BSI5c4UpHVgfsrPLGW"]

def triple_2_4_14_229 (d : ℕ) (hd : 229 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 229
    (checked_triple 2 4 14 229 triple_2_4_14_229Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_233Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 233 168 168 [
    "oGOcSLBWEZt4gmUiNmLvArsRMJB0AMm46CpFHknlDlQd6gzXyAGF6EsRReXhJpMO1ZA3SWILmwcCjeIqGgs2ssAUkgprsU2yYwibeQxiCYm1BpNCLmRxVFjuqZQh540IYKgaUZjKARqKZp4bivn2adETx51PfxHok7yePvlnPv51KSMEBoRQ9AJnmZbXSKCutFOmqtkRG924RGeiOaEVPoHLvsCOS4nsDCRCuUcOhZiDSeFw4CmWS5TXRVsMAMiDeJbvbLhx1pEonL1dhSmhjcNN795WoAeMNR2n6gYyxgnGGW+ZOM+MlNHVmx5DRPuzmu4xr1JBaOgTNekZpV2uV5aCZa+jGOYerl2cLuFOscLF2FNu6VTSYLeHOuan8F0tC/Sf8FkQFA7lBs9BF8xgBmdrLdlRgidj+QQn0+kxG3zAsQAMia8vtx60d9VzgrKk"]

def triple_2_4_14_233 (d : ℕ) (hd : 233 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 233
    (checked_triple 2 4 14 233 triple_2_4_14_233Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_239Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 239 168 168 [
    "u+1IOUBk4SZbj2t0tKuNUEjXc0Ncib7G0d1XSXEHF6GFWrzPKOwJtN3sfrHKDd1llcp0mbr3Tu3EHaYup4byF8bOMCyd39CiOz4IrwNpwhDsf2oZAwsLgITeQGdEnR4Xl80PPb4h81x6UlYINWeG3i70bgC1BqnToVGlP3CEpkDrTL3NqUE4HRaDs6euTSDJ9YQb3I6n7KSQdwbF9qe3tEEGbfa4cyIEDGTqTXsvuZbFYSiOEqxgH34M3SyDaIXuHEUM6onKIp8c/im7FsT6JKCr3opyPDcCV21IAnEPgtzusplMdQewB9DzHYlDn0Ygg2skh8RZfroWQ4z4E/GkIWapGXL17cF4nMRA0FIb6o+uAfCYKYnABuqBYNQkByDSuRecyIaFwA3ZJQais02aM8oH2g4GuUd3ZxeQc5JKa49VpFZbZoXChd14KQyBhm65"]

def triple_2_4_14_239 (d : ℕ) (hd : 239 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 239
    (checked_triple 2 4 14 239 triple_2_4_14_239Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_241Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 241 168 168 [
    "qSrCKXQEJFRjFn1HnlsaJD8jhX9XJalMZ7ckXfusmJVmNiuLfWzSQLog8VufC91q2qXCPscyYPgGwcAhrLm3xesxKVpV44EXHE5tcmEbqWZ0X4xHAP1yy59QEySznhrDtLuD9gMij0p5m1uemIT4XHEulQIcSnJL4FObTmMO/yROINCgc0cDfpa7e4Y70FH1hJ0SJKL6A/wbC9aJXPxKS3VwVAP4i9mCPqX3Od+zf9MyY9zsjAVHQJGxggzMQXUjwYEw08TgunOnECdUSZU23OTjzgbuTM3CJ4T3LZ23HSmGGm6jF+13j8W1l1UIQoeBPLGYUIEGc1LSQJeTPGnyOmymUAqeqdOia7sSy0xA28cGO64kuyGt6dVYoahZ/Ipl2Bvi+MoJIfhQgLpkPN9hItIZgRrA3C0hIB9U0gZfRGXQQHiZN82YIqEGulXgAHE7"]

def triple_2_4_14_241 (d : ℕ) (hd : 241 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 241
    (checked_triple 2 4 14 241 triple_2_4_14_241Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_251Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 251 168 168 [
    "qdaawcEP0HqGeSdVEE98+4n5QWtyfhhwSp5oSL7Z7st+RplpmXOz/cZOmE3sCCzlO7adiYwOcgU6ti5p0PapW2zLXXH38+z2QRAOR5tYCy+PpTo0kUvOb8Q33QseC/gHjppXWYRsLA0kaQBHf99JVwkfN8YV2q/vUyQpNDs5bxYVbS9IJLUmXS/Zddh5eWPXH4QQ8CHsraHDSyORXGQxzhu0PTsjrSKgogaKb22gOQ7x66UUzTFE/pvKWzkY9sscXJMsSBugXvH3kNGH9Wq+kgrNPzhjLFVZ5UM0xz6tPmcVPBffPfITaF/6O8SHFNf9L51Kwj6qHRMGbpa0v7iGQ1cKtP5Jr8ako584u8qU0FupnESIBb5ypbUTS/UVRyApmoq1Ne6HBlv6xs13GEbB2TR9zLPisOQz6RfXdO8ooAc9yWY2y03GEdokWkJtok6u"]

def triple_2_4_14_251 (d : ℕ) (hd : 251 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 251
    (checked_triple 2 4 14 251 triple_2_4_14_251Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_257Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 257 168 168 [
    "DbBLpbwrVD6MHzXARImZOJYXnLXFiQhqXbbYJpL1ASirWIIUGoJazZ0aaXiF1LXZJB2AWFZb/TCEjQx7OkDNZgQq5cHTOBJE9qUHYZZYGBrNwJUI5XhZBcxSzDNbYaQie1iWmzOi6KsIKXbePjWdAcwSOJ4B1abiDIASBo5G7LOa7MqbNE7AmAMWzawpJFiOTwBEQdnoIwKZOQSAsZDATHaEuwO8pUc7H87diyTHhT5qcd7NM5bspHQYK+aU9ZdrBJiAV8bG0xQBqP1YDvjR0AS4TfADRMhPv5IXSc1gNG7J4wWEhZB6MVTUCyYroA9LYlxHkTK87crjGEhLo6DErDTrGCZbniF1LP7pNsJEIhar4AgxGNAXARdsKeGoXYZD1KKrrVaDCKAeThfpJZlBW+IFUBU3IBzqEfbUSLNTqYyTMxSbJ7BRiQqBfFSMvwbbbf5iHUILJQB+oX/pW94NqzYDzFTKMDKBwSWdZWkwBSIJbLCLTM57Ki6F"]

def triple_2_4_14_257 (d : ℕ) (hd : 257 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 257
    (checked_triple 2 4 14 257 triple_2_4_14_257Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_263Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 263 168 168 [
    "yZEX7f8yDxLHxLVIbBxSHHDMQiJNpaQ7Ghga/5S7jYkCbXZSWbDKgMzqKGAWdzYBbXeTChICDZURJB4yXchUmiV6ZSdDaJBMFSVfgYPzBdTADscOjCQza9YGKzBUKKgKCHQHyrPW6IOzF0JSqKbdhRnaZ3TCnDJDrUIxgY4RgJZ4wEYyf3yG9YY6hOR6RMbS6zG6pfGyM8LTLAKPhMxLecTB86XnSZSzL+qRSqgJ6DvbZIpG46VD4HiBf3oYkIYgBCWaZsoSsgX+JesaSA6Iu7NthMuJTFzMJAcYwQFIbSIAHKLERMA0ZwTQlKUF6DgQXYyUEBCzZEuyVsSGGCc+AS6zIFiPPhcxLCNwcOJfLzZOpIyYFXSB8aLN6H/SfnYV3QKBjY+xesbS5yZ2ASlQf9bSKaO4yf9ZB0oFpYcHBKA7RF4ZwAQBaKNTHjILyBWLQH1hPMyOgDaTaSLYBZSgpiEwQUeCboqH+KA/gOMwDjLNriFCiMWbRoJE"]

def triple_2_4_14_263 (d : ℕ) (hd : 263 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 263
    (checked_triple 2 4 14 263 triple_2_4_14_263Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_269Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 269 168 168 [
    "EbMG8YMaKI7VOxduoReSOZJFRxgWqTggHlAELhd77VzIgTbBCAhuqeSbMDRRBRL7gIt6DyqB7Th0wOr6aqTA7CKQDKgLFkzZ9yFwwJtZDRBJiqTv5L3IKkLSIEberBlxGpJSqwXDaMljggqBvhR7RTYSIODX/AExqQuRC+JV/5U8igrafbrKXwZOARooB+ZBSxJDkPJoTGCPZoTbyG2wQkqflJBzgQlxZgRM+gSyhGrDMejNhgRr6YEJNlzgT6IOgRC8MKiXxxHxCgeLFbZXrxBuDcNrSDrZ3RIkgX+yUQSgzDbFbTLZYcjdtYVAxdJad4JT75gzxJYRTggWayDHJAcCcZjHBELV4VrRFE4X+pKZLNm6QqaPErcUTBfbG0DHhpE9YLFzOVZdJre+hZ27cbhFvbfA8gaqY75WzKRJcS3ZfNLIg7MZxDq4AzoWCLHjzFjiYoZR+KURYdyTZ7CBURQtZZUxUdjbubYUbeRobe6a25YxYErTKUQR"]

def triple_2_4_14_269 (d : ℕ) (hd : 269 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 269
    (checked_triple 2 4 14 269 triple_2_4_14_269Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_271Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 271 168 168 [
    "QacRaKxLDtZd6TRfbhNKc4hJNMIZ5VNKW4bTGUHsBWZLQJsIKsMmDGuyQcJeLKfNTNxbHV7PMaBlwfixZiRKc6EBpZ3ghMIRjDae7EyBKNsKxzbfwKmZhBAfK4BOMaV6XGhTOZArQbZIauCBKIGaqRlwGHoLAzDIrh8AZBjQFAQEjCa6bYyVLJXiJHYYQIqMMReazdRKapIcn7cKYCnSC+wFz5e8ZYQ4ZCjKWJQVBWeTa1RB9xJXhJAqaf5V/DL8LN8ob1AJqQhgBBEkLf4OEoRdBYEkXuAdSYT3wXKpX1DJCCe8CGHAhIgJyjcCTDEhUfQQ5pTcqSEULO4E4jZIoF5oIw5Jt5blgB6LTcpcoiKpiDxReLsckBbEAPjxgVBXv7LaqZSJNnxh7DLDgHIDebJK3AWqDCzJeHSQSZcF6DXjI1bFyRfR6XK5YRog4KLIQU8qNKbMUKdaxD0wgwDfOhBRzEHEEuqck7Id5WgyUNRhJBdcJdPrDYBG"]

def triple_2_4_14_271 (d : ℕ) (hd : 271 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 271
    (checked_triple 2 4 14 271 triple_2_4_14_271Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_277Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 277 168 168 [
    "UoF0bZ/bUsShxRaCiJRwFAsggTGDRgOKDqqdMzYoTUMJJS4FCpQCjO7iEPSRmgHiBDr6PLDJOUQSzCrpS3DAa4I3pQDsBOrB5Tb8TYkBeqxhFCZLrdJxYDRGlLSaDLDzKSbfm5LkqM/qW3jgLbd56AzrS36KGZa76TpygHMPbih+BasDKHgMnoIuxYGzMJ6Nfbdw7bMzaxCaegceqDuAWEpRAqMmqU5KUYDS8RFIaAzzeSzMGcVzzADpSUjKubXChSsgcSzCzwQRoPzLXqAEqJWPyEOccWDKSyTaxctgcgRZpzXgILFgYZYfFSflCCTiMdKaS0OBjFtpcwgEgrF0ALRQSBYeIjTVLMFRBWSeRCMJgPC6MBIJCMWw6PcBhFBBeKLILfHoT7oU6yOpSHHaeKyIeqZcbXF7NYTR0IcjSHq5UUjQbIhhqFZghOzKOchaJQgCIQYW0YEFCa+rXzjIVDLCDHuQHpqZXDgRLRRQTsScSqGRQipBIrad"]

def triple_2_4_14_277 (d : ℕ) (hd : 277 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 277
    (checked_triple 2 4 14 277 triple_2_4_14_277Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_14_281Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 14] 281 168 168 [
    "xTcg6ZpRaNMVFgGxxF9xFtxHKKU+JLRaNh6Q4rPT4F2rIo4Ni4NX5FMRZe4ejiggbUZ4h8oGVIBE5S6ZgNCb+CcsJTNSCchFFiYMMM7JfdicYoI7Lei4NQITJrVEAILEa+AXKCCeoWPTT7SgkaO0JBXwX6KHmCWmjI7JfcCVdCZwxKCKNK8FcDWKoFYUJu7AmZTrgRsBiqDbLbJZISVqO84BGiZm5EMoPJwIJbfmjbVaUUpSTohSiAA5PsCPRxNyjSHxRYAcPMW3oXfoX/oTFAed4MQcIwbBC5DzbXmTK7RJKxHbKJt5cyoURYRwrhxbbbjMbbFHRYoJgbJLmLCMSFAbA+JQURCHxLAJOFEF8ANlaFKAfTCZfqD1TOO6Z7ZWiiQDrPfiNYyXYpHh7XK6C6aU96VU6H1zKRJe9BgqbhMQEJwB3qEEgX9wavhJiRcL7J2rQdIWnxcTgXCRK7rQWbWmLPT0JIyeo4BmaVCZHvTIDyAQ7i5rJDrb"]

def triple_2_4_14_281 (d : ℕ) (hd : 281 ∣ d) : Entry 2 4 :=
  sieveEntry 14 d 281
    (checked_triple 2 4 14 281 triple_2_4_14_281Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_15_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 15] 17 180 180 [
    "KFBJYPFspSL0ZAQqlbpStECOaFnxMcM3DEcQYIFOpwy5MOACsQBHbdSjghwKFiLgaoAMxArFkxEIhgwCNnKoaMSh5QK0zBgAD4kODoChYmULJUDjbAeihrsCE3qBPhjAuUvTzFEDVxBQKICEUGlwxUPXK0UEnA5gswYBCOmh5gIYQsQBg5MSBACmIJCh8KqypNMN3Z1UAjCWcwU6EIF4CEYCSRpYowjwULAw4QM1C9AEz70OkgAGaElpQYq16YcGzLAcqzjASJTwQCkRBSeoCMNYhiQhgHmRBasUDgYOGUtY"]

def triple_2_4_15_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 15 d 17
    (checked_triple 2 4 15 17 triple_2_4_15_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_15_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 15] 19 180 180 [
    "MkRycOUysUpC4hiMSqICRRjhWFEzxAvDQlIu0iFgRHZQCB5KKHih6BLhXj9KGHZpCqSqcKyzbpMF1CekCI7BXgIIEJrET2SiUiAIo4zFZp1QUUknQ4COic5ACRChArFT5Ep0IAFuRkpYGkTFAmH6IHvxR4UqR4AlhEANIuVI9ikHzNgyUyRCplo5SMAcRctWj1OrEjdKizQdYQW5cCP24cOgXcgaO2LAXoFTdWOnZIJF2w8anIBtMGYaATBG6cQP1CQgsCcNESTx1AFXb4GESzxklCKtkMUo5awHzlAQxzoQ"]

def triple_2_4_15_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 15 d 19
    (checked_triple 2 4 15 19 triple_2_4_15_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 7 192 192 [
    "YZZeVYhLCAUDIrDtjjTND2mKhCoxZODFSmCVepWEjomrm2MNwOojwLEbpKkDLyNTCCWEzosFzNJqcilhdE0JdcWroU0EFBbTJNNKcI1pDAeBohBkJMsByilN0DdQtCJQTFzCAyNjcGsFpO1ihd2GW0CaqqhxBDxkcAeUAkcsStQLToMGRFlbRV0KI1lFBDSy"]

def triple_2_4_16_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 7
    (checked_triple 2 4 16 7 triple_2_4_16_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 11 192 192 [
    "hJ6YUmGCSd6UQSVURBioUZpd4RyhINHpgBYB5ZnqUiqGpiqoTRXIxkmhUSwcFBqaCJyohSmlCKhSAqjmGFiRZgROhYnoQh2cyAWEHm5oiISp0pYQZYEiRgDZSBESxhFMqeSpDRqBXgSFANRGZA3JTYiEllUR3gKaaAzJgGyoCMXYUSCIIQJonVkilmIFqJkN5hXNTmnVSJGaBVQRaMhZphZaTlHe2RVN3RzpCkVJHpyYpYXlRh5dVdUi6A5llcDQ"]

def triple_2_4_16_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 11
    (checked_triple 2 4 16 11 triple_2_4_16_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 13 192 192 [
    "RtXxhkrW8JKkBR0p0IHdmhyxJTLBMP0lTpsGzWbGWQIbmp2S6AJCslyxFqhp3O6dDRCzQe2qzZXwVAbkbQWGXJ7qVc4IjIIAhpmG6ZJrSQaRkhnGosruHrRdcoqN7tHT8Q8IbikNCnGgbVFb1lcxRYyBhFJiBuDdnJ8g1ojFJTYhaJyoJGKazIBNbyMFXhySLtFersUAQFxRBPhZYyKpQAkOkkAEjm3xzC0dFMVJKoMtrmDaJHBGzhGNnhoWxEzt"]

def triple_2_4_16_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 13
    (checked_triple 2 4 16 13 triple_2_4_16_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 19 192 192 [
    "k0C1QS2yxKQXEEJAHiBVDVINgA1QZWRGKeemTTlKAioRKNpCFKpDLYKMJDaOHkRoQuSAdSPxLhQrDUJIHnUNEARKhgLHiRMNkS2kMJAwICGIFWInBdSi0zEXqXo4kARE8AyIptGsljwKqkrVQPosVIkXw5GpmIMGsAcwGCHU5SGFBQWA1wZkNZM0MAJMEGpwpJTQSBkSI3rFlFgMhgpxyBTgGgRGsY4QAhoSNACybNUQxwQeKhx4GqXLuQOUDmGGz6EIxY01cuwKAUygoBdN5pADtnbBNh2bsaMRwQQNCL2OuCbceilaciRRixQlhMhQ"]

def triple_2_4_16_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 19
    (checked_triple 2 4 16 19 triple_2_4_16_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 23 192 192 [
    "ogKFCWq4YbsJtZkWha4E2F7QLHZIpCOIsOHWCdOTvFZWVhgF5Kx5SFI0mguoUbVCGMmwQrTjSuERlFUBuzLZgjzxmO26Ziqswc2WCHVCauCUImqAMEoW3DUHEpdYhTzsxAuGT8kym84mMB85sQygAsPz6RNNFwWNo6oUrCzMJoWkhuUi5IKnigNZaJFLkQOlECYmEJQtv6EocrGEGFIJrJb0DLhGlGzMHtnjJCkEtELTUq8q1HZtYgz4Vij6M5SHYa9oLqLEFV5QCSNXFBeFk0GdBJLRqNmddUQyrQcuiDBFR7jAZvqqCYEqh0oFJgFo"]

def triple_2_4_16_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 23
    (checked_triple 2 4 16 23 triple_2_4_16_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 29 192 192 [
    "LOeIKHYZKp4mdPyC7e2AHKPMCSycTgOHSyZGWxB5CYl3CFG0ZoYeKqXIIknbrB+MJUXLobFDvc3PssIfh9Ry12q8NSIWBqmomMsJ39TuWU7UmP20Wi4IBf6cgmlZZxCzVHqWtcHE3JXcwIM3EvJxd2o2QJhF8D8yIh6mnP9kalqhjcRZHhOAPpYf32aBxcWlDugDm6kVtGKsS5SG7w4SQfGtAE+SGxy4GnC0cqCQFFf2cxmF5HRI45CBGR62Gd1h9IQu22E50WQAoLbDSyGMM/gYEbuqPJLLlQK0ENab7SwsVTVg4ny2uCZUDTrs4BcE"]

def triple_2_4_16_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 29
    (checked_triple 2 4 16 29 triple_2_4_16_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 31 192 192 [
    "46bGz4lAci+Y3ldZfnHsUnhm79kyzF9Ony7g4LgXbvnj62OqJd3j74kw2ImOXD8BpBA9sU8FpEZLBE3RX8S75tyJYqvYcvgXgzQoeOIZTKyjfxgpdpFN0gHCDhIXWjHRCesJ71Qmx8y1IHLt5AH+MgJ5AmhuHHnTPaAzZu0GE5COZwGMBx0l2x0yIkGahad+I1JDb5afBkWdhuEEqsQufKCX5kpR8jnsSrlYFa65Zw85M020oWvIjgNQPprbcf0G3i1LjLfgTYrZTonAWpb1iy96HjYa5R894uW/Mm2cnhElbceJiA8k5uLr7OuYUcOW"]

def triple_2_4_16_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 31
    (checked_triple 2 4 16 31 triple_2_4_16_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 37 192 192 [
    "FZOfJdOPXIKOBUQCSfdPTCOWMYKHEhXFIEOkHfjhLAiAFIgaCKXIaNfNjCkWHDTTjBSaYWiVMMbcHcTMWffKHFjGHShKTYUgVjRATSgJBdiWMkgFGJdDDhBcbLZjDGXbPceOJQEPMdbdHMOaOPABNebiHaVVLjBEADZZEKTeQcQPLDXkbggDjcNZaIhfQPjDcYJMTQJHcVRJjiFhBMQHkhJeNaRXdIcbBDbaYHWWiFDSXPUOjEXjUDeiYSiYLbQYeXLKYFhhaMAbSKGCUOXdSWbibkBEFIPaNZhSbjNQWEfkSVfkEdbFjSWSHIeiXIaCaVffIZJQKgVTaiQXUGgVKNSIEgECdQQBARGGjgJWdXdLNRHTFVVRBXMGYhCDdLBR"]

def triple_2_4_16_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 37
    (checked_triple 2 4 16 37 triple_2_4_16_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 41 192 192 [
    "PcgcPhTSHSIXQTBRZYVjGGIkQOKVgaoSUEAXFVlYibnaGYNWFKJDDbCTBoolDZWHYZkPIWniDUeXfRcRgOaCCeSWGPHfElbcXlnmdKVQFnBYDGBSKPZhITADGiGIXPbfAiQRJABIGaBhdBiZTdZgHKgiLXHYUEXafPISDTGonXLLUdPPKTaCfMblbfADENcCMaSaLQDFbFZkJDnHgioMddZKJNVoSeCFXDkGMfODbmNUGoLLNHVSLEFXWfYJkPZCeTMVIYVGJIoYMRnNhUaUHoTlXIRXHLnjUGBhFMhRSlSdDIGHXLhCkSidVLjAhjGFnoABjePDkKfPaInXVZibHHLUBoRgjLleFNlgTLmVBJPPfGNNkLcoFjHCHFATnObo"]

def triple_2_4_16_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 41
    (checked_triple 2 4 16 41 triple_2_4_16_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 43 192 192 [
    "AGqWidLRnDMlYPGBQOJielqoZMCCWMOLVPomaiWWkffKjFaLlWSOkNPeDqmedqhkVWIeapnTopBGpJiPHmDgfiLbhOdHjkUbKNnHgDHCfYehqjgPBXTYCIUEWSKhbADpWVXhKheVdBZELdPELgSgVeoWjXORWVHiXFIBdHLLZEUidlDhkNZhOUjpFZdYPDnMBfCqScVJIlTMmNfpLPZSaMCGkTnnqTPVBgKIbfpReMTEGQKRidOIXpRmXeSKpGDqeTpHaRTDKRPZGIgnUHGVLNSnYMZgKRfHPkToFEaYCOfboFLdlXihBTVThZbRdkNEdeFQpYXbgZdgCBRfJoQRZFPeJjWlEOOmKTnVHSQQJphaHDUFZPJFkhEBTJHfOUCl"]

def triple_2_4_16_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 43
    (checked_triple 2 4 16 43 triple_2_4_16_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 47 192 192 [
    "hTajTSbekZWCOaLEQXsHlJOYeYJaJGUFeuRaAZlEJimoMYObaMpHErWENAUkdQGqMFrTesqfLfmaANDprgZIAZbbEXMeXhkBFtWJVlGOatoXcMcnRHtWTjKqIkUoqZYUqadZWtVUZqTstgNMqcISATVGUWrqdGMqjAXOsVEFPPLLjmMfkHhYdBWkfmNQZQgrdJqYJLoiWsDrTqZnPBGhUdTuiudqdjHlrUDrSTGNaUYGOkWYZZYFgTplfXZQZgohsaugDBCcZsPYFeuVuLdVCopuklDsHEXkQuhHYXaLBPJOgurrLoFAHJpUNQlVRUThKtlqnnEaapZkkWdZPodPdPjhVbPqiNaWGAMoZNtVQQSSGcpIdUHjJXkdIcRnLnfC"]

def triple_2_4_16_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 47
    (checked_triple 2 4 16 47 triple_2_4_16_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 53 192 192 [
    "zKiZLoggZUtffZuAWwFKmNmcCuNRTdGeZcFMb0DcQyPoSAvSeZcVFfAQlMwzrYnIzlLIfLmYxcLPZaASKFoRzNtAChI0plRxlQEfieyzwAeuomabDvZu0XChqRvRHDOwlwzumrfElMfdhdFXjaZVPySuSQFvQLFgvvciutlSpvJjptkeLrWNTYDymxrPrSUCFhmDfaqqDNQssDOAJKrhebeyxObTPwpuLKNjIBZcbgCI0GoRLXeYytHPDDyNhsWgaSjq0gTLmLeDWaUZuTsHfdHSvRTdXcRXOYybaXExYzvZYutjXjnKjkUQAMpSiUQxGHqSoQWYxpUvzEHtUekdm0vbdpOSjnsnDDnkeEIsGDWJGEjmVFqURpZciCFTFsr0"]

def triple_2_4_16_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 53
    (checked_triple 2 4 16 53 triple_2_4_16_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 59 192 192 [
    "glRB00xmmJfI0U5TEtYSPhrglDoUl1BUnsdPOnnbHlgNJZDFq0bq0bNndpB46KxAvFGbgPtnv2J3dgwbTKlVBR6XGllqhvRiknZchjUmNhqcHKFDhoyPlj0RuffZo3yBKZpTaj2Vj2dYRwGWCTmNmLzvWxoJiRlSFSxjANil65vCrRhsgt3xmZxw1hoLmbZa3sZ5OOUqqp4rOTEVzcLXd0g2s1mTsM5TeAzZAJVeLIwBKvCgSLbVNymexWmcZ562Lfg4P5SS5uzLqDEVcubNh4fKwZtsn4iAgyZSBvIsvyQ23S4dCV1LevVfXX03QtTrpxpoVPwqLeDxF0ehfGkNTx12qmUkVwkRbyFMAXqLeBG6IVNlrHCFoRFjDNnYoQRu"]

def triple_2_4_16_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 59
    (checked_triple 2 4 16 59 triple_2_4_16_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 61 192 192 [
    "GCLra4gb35XYUX5wijVuzRFmNV8ksG3eJjVJAB7PH0jeuiHsZnxRkJ32nZ4AyQo6YMZIGfMZDJpm4JdYwfdP3Vse312jNy3xXdHQjVVu7mGZeYjwRHbEpgp5Pbn7qkF1emGB61gTVJFyBdpSsMXbPGXTrk5mL8VRpCMRPj3ensVROe3wuMKA2uH61Dg0W7RSy5nkJK6HMIPNVPIa20TeUbzujTCyixMBTsk2SS7tKiVbLXCZ6aBadk1tSRVWoYqcARPMWjF2rJAwgUfS0KiYVqEyARODTzCSJVBk0gh1kdJiYCW2BSFbVOJ1EtSiYCodV4PLNfuB7Jx1suEnYGdRQraSBuihvdloK83WXNDuLnUW2uDlm34AimbgEdtjyBW0"]

def triple_2_4_16_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 61
    (checked_triple 2 4 16 61 triple_2_4_16_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 67 192 192 [
    "eIxzjwHOioJAiZ96A5WJglWZLHGNWi4jEwPqIE6VuJ3eFYzBB+M8rzEdzM1i2JVSEUT0nZmwUSFHRxCkDkrKS6Fzgkbk816EgbMcJ0EnIEosB2KWhGYoCrCs6gI1vGnYZjUPECgsCXJAN89wBjXBG9BENIYKB6BGdqWhYjgO5U8pEBd504ImnNDy0IwmNteoKoqSEYVYSDVEqdo0FMtoY7QlZVUNLHnOI854ggSnC9I4MQMSMCDPD8gphykHXCpwnhCy29wDsVcelgBkdtoBaDIhSG4ZXqLC08LzgFTyNIhjKRYoAmJKbMM40lI8iZIhDRQ6YR2tUOsV6VwK0gUTXtXNOh7CnM4cZRyhC+8QKFNL5u95kOKUYQzBpUhQRo1uHz+kw3gCMAl60Kd765gnBfQWczHFKL04KgrHBb9BzGXBP45hlbLyhyzFEXchoQtJ"]

def triple_2_4_16_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 67
    (checked_triple 2 4 16 67 triple_2_4_16_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 71 192 192 [
    "iqACnBEb8pr2mMFKSbDJRi8ZzgvDsyMsWAKyAhAFBJEqhD1nbpOJgggS4IcokjSsWpoDPQJkVZgDil4UrmJRkikoggHxiE7GIX16Mo4DaDV8w1mGoAMwWkSDlxAGJdkYYixCYPWkIyQi5ARxgQgCvwRytalEU6jBEvqRCRkP9soKyqhBjYZQkiaIagUlBusNQ1GTGd4ZhihQAAQgiVaaVchjRM+sZWrWE6cwzubRkohUkK9IYKixBDkIankc2qggUxPqO0LmBMnIAcTvQXG9CQgPcK+LEKWT4kawlRYeRiHEHD0hKDoYmUJhIudNGVZEGHJkRy2GEtOdxIuCd8h6TkGBuxCRPUhg1aSnQCJupYMhzMKB0sgQEx43nW5AtIzQFqo873KKF8xzIqXBMNo4JQOioaTGRwYJSmFakAizjQB/AAwoQH6aEwDQJBpYRRjG"]

def triple_2_4_16_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 71
    (checked_triple 2 4 16 71 triple_2_4_16_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 73 192 192 [
    "aU9oEsNJ0oYDLgeIEM2Mbiy0LHkCe2JzHATC1Mc4JbcIozDCQFjtCxrVAOyjnkDm09AiEZgAyyHqGtMSzHmVKOBDUoEQ4UbGiE2IJ8igUuqtgAGaAqdBJQLOO5ChNgInN6XkOdGIY3reHp1YIOULGBQxtGj4FZXjVSSZT0peCBUY3tZsYhJwCUABS8BGS7E5LCMOtyoBoJBHutpgleKCREgug1+gylnQW8tCpsJ3qUbiOJNCCBGLTFugBUqfN44yCAjOqY7HCSs8M8WkXzW0I1CFPOQCJDZGUIJxoEsk8YVnbXQoSVsA9SZqSHhH1ZxnvBMmVCRiLaGIMxqJJKMbEtVA6ETlwiSCMR2ANCAgqUlFR88LAihfodEZPVWyIriAUROsQHmeDLgj4EWum5iziFIcU0XvbHwpiTsdOwwLlNkhScRkPDEpcCALCKqUTmOK"]

def triple_2_4_16_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 73
    (checked_triple 2 4 16 73 triple_2_4_16_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 79 192 192 [
    "nuEbQjGvikA5OeFaABiyX++NqlDlBboSSBXcKi72le6KsCHxMNaCS3sQEO1zhPQCOEbJOPCqMkTJMleJCwKegUdsgHDKflgWFe/IC5WKa2swMBhFTWWsnzgNECc0CJlYYIGtbjOqb3RFsIaDwOHfMmIxjdKE6r5xNcIaZCJGRwlhFJJqCk4UBSIWlgELHTSejQnMMxYZnCS625C2QeTm5oVLY5IK4IBSCCxLZtaAb1zBKTFr96lCgiAlg4MFcqpcVRhXoAbkSMFjoKXwc2Cos4ROMklhENkTM0ynqcFQ1pxCZnKKLSLD8SN6oAECDlpAIWBrcryMJ1MKsRGCsqkMGRb4coKDlhiSAJDTg5QAkFODAKl04pN+AQkgqT6k4gRAZIy4UIqaNp8wUAVILEg4DZNVcSSOkeGwoZmNpGSUhyeyUg7mhYecgMSkbLa5kQze"]

def triple_2_4_16_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 79
    (checked_triple 2 4 16 79 triple_2_4_16_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 83 192 192 [
    "UAAQUGi2m86IHNAgBBWOGg6Rj5AbJzNoEzVEok5SMWcqVqEGULFZCimYAIahTKWMsYqJNJhediFhTGfm6hJkRoZbpBSVgB1hnROASYTFGARMT6DVRD6jkwAgYYoRteAzRpJNoNhaDmyCKw0CoHgp8I6ilOYcGtSyntkusg0XgWkCHGlzihIHqTzEQ4wMCTMCx5iaJHSkGMNAXxSFUKyQk8Xtbv0szRUdsAA4RIP6ahEzmPAMOzItdTY5zRTdUo1MhDoLXRqExMKKpCSjZGbeIjMVVC2EkqLvQuLksJ8yZ6UNL6EdgTtI4M9jnlZGXMhVpSAjUbJhGZiGgCqFJVw0iTpu8J9JIKPYJQSHT+wBF0GkMHQsYhZWAupgnRKZQYoziEWQL4leccKZpJbGgGj4GYLb8sBkoggtkFpHFQEL3Ojzo0z3qk6eWQxDHSMygZAb"]

def triple_2_4_16_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 83
    (checked_triple 2 4 16 83 triple_2_4_16_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 89 192 192 [
    "AxFrAWAJLJFQJHbSQkZ1NdCOVwKCHs1KmHDnq1bwGp+uOSyklAx803ApnqCLmpNRdd7kmDCdVAiAqIk6M1PSHb0c6CgM85TCOTOUgyUQlR9YZVRKiA9QzgNTsMBL0IKBlagiRawScXrHGkpyQyAfAWwXyeA5QUIRpTwd02IagcWMRlLEkML2Os/cBrGGn9gOsEhrBaC7DSZR7xYiBAuk6YTUJrY1UVAlzEC9pAAge4AwjejOqSDiRfgxo6goLNiFanmLQOsUkp6IMd6TOQVGQiThbce7apNWMSFHNhf8FQ20WCXASJPsM2psilYLRR60gZiiI4zmgNrlq4yEUZFKimlOKVawGdaUBEJFoB6wc5rr3exAHDhzag1zvBMb8bKOSTHE9ykRVLCBFUNMkswkOABmIcQTZOitQz1AsMEsTNgEcMdkVAChJ9DBoXGagILa"]

def triple_2_4_16_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 89
    (checked_triple 2 4 16 89 triple_2_4_16_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_97Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 97 192 192 [
    "vcAtJrLzQs4WjTkoRZzubyAt0WOQl2BZCrX3WZQTlOcdt0E1a7WENLXqUns6qRBVvFd2oGP/+IxTc3Q86goSh4qQqpYxIWbZMVwGdcpoD0yJ733O8y1M10IOt4kkKMYth1nybF5s4FXMTB0ZzltHOdohSL84dL1qcRosIhAIAH1jSTnL3UFL1aYreaywqQdw72JVfaaRrDha8KVaWdlg0FxSlvsZlFHOEKKCViZcjuk6xJZ0mbFTqeDxyK0QXYGcXiBUXs1qGLcUIy6TfYgIVwmHRDVwarjXrVgSKMd8EgY0GXwCEoWGlgezhQHMg+MqlrzOUL1UrARyEkoQB/ltnmahUKaUvnjkNVxOABvUExXKaIANjrf+e9aUpMTPssqOA+gmrRGrygoA2LlHWF1TBmqklb4DD50OsSHmhUYlmWgUlhDHBieyKo7CeZMab50p"]

def triple_2_4_16_97 (d : ℕ) (hd : 97 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 97
    (checked_triple 2 4 16 97 triple_2_4_16_97Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_101Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 101 191 191 [
    "4ogR04cpQSrjCCWHyBoxYbnmcxlNaECZ2XL7qYzXEDWuCkqoOScKNp4O9EJNKOxj1U43UtdiowT1HlmG+3RADQEYRvAwYJlZ2XZFxK2Hw3e2dEPj5+lbKEpN+VqiyEF45oqwWmCMzJBtLSKlsJbR5BRGXcl2My2QYecCuKVT0caZMnZqyyrKAwX/Z9SLK+eVYjUHQARmSNYYMGr3tjPBWylPyXJsFCvt9qFiA2J6EvKaXPEbp03AKkw982rYGLSmROq7QOGptgCWEbDnMeEvFsWBncuAwvGqAIur0xNFThHGWjQZlwyU6qWSjDmbABwRmRS+wMivlUddTCNaXpCyr2obfUIXPUGLQDAYiHCRunEQh32xZKPNnyt3IxbohNEiqSLgb6sLWYhMYWI0Ad4aOxjicizWjbgVin3uVntFTzsC1Q5yjFFB504sDjL09I"]

def triple_2_4_16_101 (d : ℕ) (hd : 101 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 101
    (checked_triple 2 4 16 101 triple_2_4_16_101Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_103Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 103 192 192 [
    "3K5BiqqAteBZBBRIq8rGTNf6D53LVb5xWPTH/aVbzrShNzLZrEXCDw4wSYAtzWtdn1o7BSFklRDiThhGx0OvHl4wlQIa94RSjvloOZbXGJAB6hCbXAP5X1CeMSdwxylgFoWGREDfl8IuM2a2FPgVHqwQHgy8Wz2xX5cVzA0GOpZuXry/4StEBx7iSmRFD1ahDolDbfB9ZDRj8IWoQWG3YGHjpe0l4qVGh7s64ESOFlzX3xFNqDysN0gJ1HkckasSM1NAhQh6ojQfazakbygpqUFWC98yU1X0Y0FJBlBIRVh4Oe2JLbiUqIBbEMwx46MmoL/WZurIhPThdzWkQjmEXlWGDIxgjN2iMwK0NR3uYS3fJyiCRlZnETSDhTDxJlDhlAwZ6j4l7Q9I4YOTUksBnEfETyQKyZ6s8IXYG48jRLriwazoxoENRbZYFYV+CBvw"]

def triple_2_4_16_103 (d : ℕ) (hd : 103 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 103
    (checked_triple 2 4 16 103 triple_2_4_16_103Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_107Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 107 192 192 [
    "J2pjYiYQwpIGwyLLgCixBfqFOnPiFsee5uFVTNL7wSYu10BrRENGt0rKhVD2jaUTOZNWSGMoaLKWh4UHOEmCMeY5soc3SdVnjn2290LIw+qoL9mCA8+AlTOD28R5qA3aJ23gd4A05kKcSWkVAidiJ+lbMChNFD0ZrI8t6V0B3Mqa8EMFhCQd4oZCjNJTJQ4RGVpOajSV2VtDHXjKSgjl0SyXyVHNKwkZaBL2Z2ELNfNhVGADvZpyytCQhsWnhVhAI4qsyw0hPpXecuo1bkEnsxwA9CXImqGjcytADrYU26KKnQmhoB6UU3gNqPGWLlK3EadH1RnWZGaGgQ2elNZ2orfaopOYGBlOGIEkFXkIukBvZdZs7Ovql2bGwtfyMaAXTQnwoBUWPjNjIJDAr+9lWYMNIlYRxjbm76oT+aEUqCfUIsJ4xlEE/RshcLIRqGLO"]

def triple_2_4_16_107 (d : ℕ) (hd : 107 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 107
    (checked_triple 2 4 16 107 triple_2_4_16_107Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_109Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 109 191 191 [
    "LEVc86oQCSLtMSwMlm5oMEMYKRvUcGNmKux6y1JzqRBjJZBMKahwukLpw8Vr1oBlYpjiBzQ/5S4FLOeUxppQfNwJRWi8OE2sRDJ5pgyjtLpKbDUyoYbTkFwkDWzQokHjY4HKDSumCWyAd8GssDESPkeL50uq1d1FzgS895Mr72d0AMJjqCpaazBCLkH4IpFL9kgdqHuTZXtnpELzwXOkg5zTrqecbxJspgShAumYLgIRpGhQI80uyhDtF8manoITNFzoPAS5TwOS06SVcq4UOUztnBjO9wELBdyBOqjUqBtGG7GBKLkNaV05HWIehFV6AGZfgO2mXApdbYT0t2CCMntPCN7w0rW+GJRDkBHE26FJhJg6nMiCvuqwseCyxFFkVPIn+iVlysyacierOKmVSARM8snLB8IOidGcVygEBwBj9oqyHzkDf6hQsv2EbE"]

def triple_2_4_16_109 (d : ℕ) (hd : 109 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 109
    (checked_triple 2 4 16 109 triple_2_4_16_109Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_127Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 127 192 192 [
    "IlWLvFg7eFTUF3M655ShgxPxz+XIuu2e3GzV7RGBYER9Mf1K3Lq2darrIZPEpxHOriK2zRDVW0Mfji9PZixiA9hQaMHw/UgcJ0Ss8M0ZullZXwNCWqm97vLb9NKpgzM3FMJF85SB3K56dR9DhWAVyLaqywGek5E8eJYUvUjw5Q1+TuErsxn8HyvM318rc9yPlosBRt435MDIhTTWiP8yQHLvXlXFlV45v1WhxU/JC1ZXVRnLMMad+cidQCwvjgSKRSZULQpEaEECqa94MVyQRMr5aBFLaADjpwmiUWpOauvC8GpRa/Vi7k52gKEqCV1AbBLFWAIYN1X8FLBzoOFRVjMuo55HjAaphPoHV2C+GbzdmFzq01yu60oxLbXcx2fmb6QibmAAX9I55Xqf61nvF85xLHIqRhGYprZfXoDErJ+bPW28OYhnVcaYUNUdJ9DD"]

def triple_2_4_16_127 (d : ℕ) (hd : 127 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 127
    (checked_triple 2 4 16 127 triple_2_4_16_127Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_131Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 131 192 192 [
    "fpRHA4APIA2IKdHRjVQICM1QeclD4lQgXszHjtjK+wAO9oXbP8XKTlRGug3OzwWfAKWMs93eqA3J79SA5kXCfdHM3UEd3AodP5jOCaSC5pBNLAwf6BVZ/FkBwkwPAZCO3cCEY0GQXJxGWYid/tlRUk2C5IzYOYERoE4OM51N5Q3HJcGHTwRW/00fY4XGQMkQCRyMo0mI2BwJf4jf+sFLkljV/NnV69iSi90EU1meSBWL04nTIshQ7BTcDAnf24iNJ9USAc2CzZUPyhhfAlXQ/BGgHh1ZWEHBV1QRA1wLHsGIkECLt4REph0LXxgCJ0CBDxDLbNFPL4SDTgmfRdkgThGBApXWCVwdiQCSzwiDwMHeGtSZCokd+FTSBJTUUAgSN0TUW8ySoNnAZZCcxAEEZ8BRFowG0UWS1pmL/ZzLQAkPLZRG65Te+0XUHUxHyJ3PMIyI6MhCHsnXgcWMfpEGEUCWCgAWGpiXSpBOZtgRaN1KpREX/RjYEsWCAtERoxGa"]

def triple_2_4_16_131 (d : ℕ) (hd : 131 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 131
    (checked_triple 2 4 16 131 triple_2_4_16_131Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_137Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 137 192 192 [
    "7BiGYthKekgMOwierhIVW8TLI93GjMEXp4VJsB2IeU3HuJVhE4hJg40OetWNuQ3JW4nVRcoVZgESD2QEIBxTL5lEpZ0f+5kLqUkETp3TylWh/ZHBXQEFOl3DrclAI1lMvMIZexCV4V4JE4mNEuCXgJ3bu5XD/5neKFQTLNHSXg3DwVjEu9HIkd4TQJFTn4kWnkRVJtQabVXFPIkefM2Dv0nTNBHBFxjS6B2Zy12gwUSZnJCI/gwJyVyAiEWWV43DdkUViNVNNdXJtFjH8IgadtwLCSxUDNgW3Y1P6I1QNhyg/YwQV4iTlcDZvgnDxUHbzRHWGEyYdRSNT9FLIOHQHdoUjwVOsRHgwoHIe4BXq81Fq4hK5dkLiYhTTIUUSpxROJlSeoCMRJ3OBSTgEIXRjIyM6A0hi1hgMkWW85xfk1TgiYHUfUBAUtXf/k0RrkQgNYBPA5HG+w3XAFAJFgiM8YgYeE1hisGZMlVEQ5wAxJjERgXelUYMQJzQ4RBG6oUP"]

def triple_2_4_16_137 (d : ℕ) (hd : 137 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 137
    (checked_triple 2 4 16 137 triple_2_4_16_137Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_139Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 139 192 192 [
    "90VTUEBcH5UOzRCcqtAKihlJmk3U/4Sh0c2BuBGDs8Ugf4yW09Vbg8hVMRxEisEL/1lCZV2QAZzLvFlhrEYcGRWSU9BZTRXV60iidUWDMICUeVgFe1GDTAlNjRSbdJRDHlDfE4hWcFBNEQFC+YzJW1iQlRHdBRjL1hxZQU3Rh0WQFxDK9siXNAnICF0OR8iLO4QKlMAIQoyRtIlFaNAfyREU3AmfBqSAFwje2dkFU5nhhcYJNVEfuckeuInEVEyWSwFfjlmNIqXGwMkNCV3OSZ2P/QCcN8CDjgUf6Y1czgnN6FBE1ljNp83P5RkXbsGTZ9kahYxHpdDcmtGVc5ngPp1fy9kNw1xfZtVZOZlYFcweQMicDe3N1ByWHQSRGtAdOV0SGNzMSFze7MkAVRDPxh1GTVjOZUyIw8AArV2TcsEavY0cip3fLg1KZBxbTJ4Z/pRLYZQN0lRaeUwZwllbik2YqsFTFYXRD1mTQJCghxES1IwMfMST0JiT0Jlg7UDG"]

def triple_2_4_16_139 (d : ℕ) (hd : 139 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 139
    (checked_triple 2 4 16 139 triple_2_4_16_139Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_149Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 149 192 192 [
    "rgzLvoTMqkIGOQEPtRRQw1mFOoYM3wka84xA0AGISmgcSljezZIjJESLeshNAIGdXMyJMhnHZN0j2QEHshBCIYyDyE0ZfYAbZlVQklhFD1SS7BnHpNDIl5mFnoAKKKoLKxVedwQG1hmcp8IaGZHIKGFM0kBYLIQbN5ocJVwEbtTQrJ4R7gxJJoWYPdDGSemSmsYaKBRQpUhIBFQJuYlgXhgNHmVW980a6cgdxkjgOMIijJwIgwlGHqmW2FRJZY0AAVyN3EyMBhRZ51QHQ12EKBVa5ZxMnIpVdk1jtoWVGM4L7E5DGSIleg4AzRANFxYQyx4DpsgEyZyfE94GvNVRA82ah9kLRhkTnNUjG0zGkV3PwlyfpcBFrBCdRQGa9d4M6B2ibRVWsMkhpI1L4EUDppCUy9Ch1MXF0MzF8AjPds0eJ+1LFCAdoUQIEAWL5UiX1hGGTihhQJTWEuSSOMYBiEpeH4hHsMSF4dkWy4CVOmQUZQZOFeGiHAGaaJEO+IXS"]

def triple_2_4_16_149 (d : ℕ) (hd : 149 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 149
    (checked_triple 2 4 16 149 triple_2_4_16_149Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_151Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 151 192 192 [
    "25jlj1BN50lMGV3KHpgXPmRLQFzPF1DhldnMulzTAQ3GG2hPMsFMOYUkN8RYCZFl2gklCxXPHWSVfsoUowXaSeRSHaHHHVkADuwabVEafcSbPaRRJKGkpchiyZ2Vt0gBnEkjMAhcIMoPKq4UoUGKiIQKE2RZEYmLa4meiFFLatSNgFHa6ExLVtoa+UIBwYGSuRYFM4QHJKiNBIZFJaBiCy2W4UEEvtQHGBRU9ZDdnwHYj0UdGUIeF1yAKYjjY14bDthAo11LlQ3MLQUQJMocQUWPOWTGN0hJkB0MSVCkAYkTYFGVL8Tg1EnIuRkfCijJeF4h9h2NaJQaD6YTGKnVRMhiRkzEa44BS8lBhsBfwVQFzJ0Yf94jCEoSUhYHQc4LGJJjroiWepkfrZ2Ado0AUkQlk8CTjsECARkXPlHIVVkc3MnUm10F1wkcyYINctIWpgnjvZ5K/RjEOh1dV2USuEmH7lyjUYUP094INwXX4k1Z6USEUmwWpUjSSyHUrVAF"]

def triple_2_4_16_151 (d : ℕ) (hd : 151 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 151
    (checked_triple 2 4 16 151 triple_2_4_16_151Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_157Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 157 192 192 [
    "74xgY50l0gWRQ+SK+kkEg51LYOBb/VzRf4jDFswAGwFHVaBXSQpQRumOz9lNuMjXsYHXglpmjkGEol5Pn0Vcy9mJc8THJ0hO/10bdMYdSeDPkJjdjQimVR4HEo2CJJHltIAE/k3TWiZHIYWNU9ELXOwZT9IZTWSlHgnG0lBjUm2OXZUJmUZlU0QKctjJpIQWaBjVW2yCpMXCfVwZKKZaocQX6x2JoAiTHl1EL0Sd80HZZK2PZAnO5xXhqJkbX8TZoEGNKGAD1o2Ea8zShsQe653PKcnY8MzDfFSgTe4lRKoF1wDX7pygPpYX1U3cXxIOH8ilu8ifgYInGYDErcTEPxjJOZoMuIoBbliACGyZyA5ZTWELN2AnmtjHNi4P0smS0ZWm6tTkBtgSxlyMnYwdvUDMvVAiH+iFa5lYXA0dYlAEggidSi4gB84kCyjGSsjA3E4NRGFH05YKHkRXpsWWRtEIgd2OJ2odrISRJhDF/BxaCw2LCVGgS8FDoxnZD9CH"]

def triple_2_4_16_157 (d : ℕ) (hd : 157 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 157
    (checked_triple 2 4 16 157 triple_2_4_16_157Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
