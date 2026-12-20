/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateData/Sieve07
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

private noncomputable def triple_2_4_16_163Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 163 192 192 [
    "u5IGT9FfEMyJtFlnEGodsB3TIZoDTEnjZdwcYUIWSlnNvckLj5gCD+CWLJhTi9HAGd2iLeFB+glUOJ0KCskY7wWf+0JnUVBWvtnCoIWfJVTBaYYm+lUUOVoZvBhVO6AhHizTZ0iFItCbIiWSie2V0FTNAU4W4Q3O+wlEgcmUBy0Ja8Jl7kneyZ1AR4SCMm3cIhSTSJhVHGRTTBKbv9kQK02DQuhYmgFkkE0SyBmLOQZbOY0dA0SgDiXWeUyUz1COrpycgioTb2VVsFgC+QkWuZWBTozh9RmKUWJYzxjliSFaZiVQKB4fXxEKPM5gnlVOAJoVBA2TMdkAYKAe/oHQQJQfd0gM6QUUuBpggpHE6E4glIxCFVEEnZVDQMknVhYE88xHZN4nUSJK/h2fUC5b1tCMXVlYaQTNkMTEcaVdy9RogcWZc6BLUyZkUulCLOSCJ1ZcOppAPmCABGnkt1JDzshSbRkcQe3WRGDLqNHjcm1GcCoFAsTEQcWJU+DKYszh"]

def triple_2_4_16_163 (d : ℕ) (hd : 163 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 163
    (checked_triple 2 4 16 163 triple_2_4_16_163Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_167Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 167 192 192 [
    "g6DRlpxTDKRNSJEMVeyOcpkIIVwZghDlYSXJZR2BC2FMZkCFDKmeRRwQm9AfnkpbTy3WEM6GaIAJjuxo8hppvh0NVp2eBoDNTGZp/dBLbkiSUmIU7sjUGliRL5yfh25Kf0xh6lgVgEIezQqDnkTm4MYhi0HEWFnFEMEF+gQJxpAmeVEjek1JGhoVnMJUrJTA0dTjdAWeTkTe7shTYKlcUUToQW5gJwXjeRUEFtjjSW6O/oUE3VoJfECY/JYfcaCDPsyHEOXCINYPDMyRkkVMWOxYX0JgOejJeYWXcaYmKR5YkMZOHy5QkJ3JhAnnk5HUOV3HLG2P6gEZ34CKppkOOEEgeGajY2pPDIIUetlAAtIGrM5ojwIoPMUTcEZGhwpFLOpUWJBb8VhTQ9xlKG1Rj4nZdphpshgXKyyWlSoMgI6nkGiYzRgBaqRGR90EFkXUBc3VWdEnwZFOW6xWxMHlCkzAflgEPlWD4V4SxYDYeFgN0I4SYEBlEN0dUYWFZRZo"]

def triple_2_4_16_167 (d : ℕ) (hd : 167 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 167
    (checked_triple 2 4 16 167 triple_2_4_16_167Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_173Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 173 192 192 [
    "w13TJ9jA0tSWrURdi8yZqxmgGg2balCi+J2mYW1BQwGqJAqFVqxmiA0m9kDDk2pDF6jUGqxqzpjXUgUUc0pp5AnOBFJma8DYk5HLLWlieYKLPl3bL42SG+FOnSkLCEwQeRYi5USXaU5DnpiRM0jWGtant4wcZ6AIaYiYG9FLVCzmrd6M7liEuE1KfWHLrB0OxFwdHEUNoJwjAJ3XdJhMpa3qm2CUk0QYHJVqmYacmegRXpqAv8FhkUpmeEFBodAF7B2Db8SqydFqXNIcp9EjGKoVhqIfmulSeZJJqMwnNKYUBgjCOG3WqNSJM6WDDs4QnCjnIcxo9BybjCjiZGpqAIBecgBKKqEJsWBZMFlk7oSAQRoP79BkBZpSpe2bjVAlTsRa+YDWlu0iTcCCNiAjBZXUeJYNEoGDu0DGftUYi9HmASHV5xKIaW3kDIEkSaIQkBAGVV2mQNCp6JJes81mWIXAaBUhbClJzQoAaqlHaNlirgFr/cyabyAYe6yq5N1o"]

def triple_2_4_16_173 (d : ℕ) (hd : 173 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 173
    (checked_triple 2 4 16 173 triple_2_4_16_173Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_179Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 179 192 192 [
    "ccFTv+EQFCCeFl1hKcQJhIHifVQN7tycSe0DlWBmOCzF4kJeGx3MWKihYYiGcWFSkVam6pEJP5msbFHOGBAkRcjla2npD05l/lUloJ1Hx9IVdk3Sbe4OrJ4lNBENhaClQ1plIYDQ5lKWNeHM1BbfntTeDthNJUhiG0UAm+KJYODO0cgCkGTLxpFcXtpO/dTe1wITDRICqpzJXpQNra2ob9yIYdjNiEKTHSoR4sgq08QUmESPNYCNTEADIpUFsuFR8VwGIUxMcNndpEAWfWaaxJoVomaSw1FgCVSlckoNKNVFNpmhRFiUthKrFS2VSgiU8UhHeFLmcQCLv1GC755OZeKZH6Sh98gButFEAcFFjCkLKG2Tiaki/8FQPgjsnFnjfERDWulRvugGjKWYREwartqEmw1MRBIhK26Z1VUKE94M5g2p4c0NXoFT0RUoRIHLQOpr15nIym6R6MUiZk3YwJESH6DmimQjWEHkXSlXZKVMgm0OTBamQlVrP64TdxSk"]

def triple_2_4_16_179 (d : ℕ) (hd : 179 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 179
    (checked_triple 2 4 16 179 triple_2_4_16_179Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_181Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 181 192 192 [
    "HMYfuyVBwQGhwUEq1ZAhIALRFMSmSuCss0qiGEkiHupnaaTmrc5XRkoFQKEsR9jJ1Z4RV46BgewfG5DNxxHjplpGd5VPGd6PfMhBZVjc15pe+tIR/5GLCQWfr1ABtJpczSCAIoXinEjSZEaOvkXrUtKj10JYRBiR9tDj5A5Y4VogBphfyWVriOxTnGpEfgIAqeCSuUFTeQxUj8BQuwyrV1mciRqGK8ie7xCg/g2CoN2mXkEE9YYW51ljImVjFU3MoSGcOI7qVJqYVtiGAmqYlqQLr+GOG9lCdBhVpOjVcRjEJRHVZhSotdmfgWWVwaUSUOwE06nfzYQAVeSphkRKxxVec8zCEegPh6iPNQgk0cGTZoJpSmkVM23foslOwwAswx3Ci8Blz12UxEpBzVnlLEHNeM3cnkzs3BwcSO4kjgUOQY1XL6UnAdxXHG1XWRyYG5VJu2GYK9mji4RO2RKejRCfEOGqwOEed8Zd7EYVBmSDPZTr8InLewibx5CFYBSQ"]

def triple_2_4_16_181 (d : ℕ) (hd : 181 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 181
    (checked_triple 2 4 16 181 triple_2_4_16_181Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_191Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 191 192 192 [
    "ECwiltnMx8DHudkvVsJoEwaWBO4JgYbPeZmsKcVgnIaW2cHqnGULFY6laiTVaa2Za4jMlmCDx2gopAoeha0Zsuxqc85m0aihjY3Xbk6o8SnXRIDTsNFcTa0k2U3KQ9Zr7OBklA4LjeaGKdCq6owiBohISQiXLMojo+XcxOSZdYQFU1bhMlFtAkQVKmIYX60eqqzt92xHhJUWKkrZZsFhsE1QMqwod2DRSFpg9o4LpoLbAeXrvYWPtgnNgF0PDMpr3BAa0i4WdF0hiGjAVikP3aSD8hXc/JRRDIrGrGBfxpjOTFKGBSDY4FoFsOFgb8GoY0FllB5JABXNTdjCkgEANEGiDpFsRYWiB8gCQ4ZDHwFOqklCQciL8cUSX0VWjAyVmZif2yDAQEhejNzBe0Ho1E2k+sYUXlQpwIwGa0QtEhrZy8Ib62RsA06B9glWDJQHXM2euCotsxwqxMmDSWTUYejP5prDREUnWehfBpHSLJWi/RSCIxYQJNIpP+DQeZBa"]

def triple_2_4_16_191 (d : ℕ) (hd : 191 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 191
    (checked_triple 2 4 16 191 triple_2_4_16_191Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_193Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 193 192 192 [
    "rJ4TiFLkggHIYuEmA5yO1WoTj5yETMDos9hozhCY1JCT5arjGBAGDM5teMVsFwoFwertgxgTf0goO0YhElIo6qYe92zoc1KIUF5W8kwZj5SOB0DecYICFShM8FbT35IY9ejQNx1OTCqr8RaMw0zUvZEtYRbQdi2PgebKO0hI/KlgArmVd5xgOJqnD+yf9U3HhpyYppzPKxIKWIbCdJGlPyiKXaiLYOjmqibASwlAKUjP84VUzC7Qr8ib5SxavNRGt63I+CiYBKZgStiUBV2SYgXJ8W2mbulQqOoPcGXAY2HwLxFY1NQEd1Jua8roA/DBR5FDK0lm4pWKUpnFZ63MYhRsv9jF5WVS4AaYT0LZcshW0Cmh/sQUBQyrLAACdQhEFhnBPGDdZSCWGJKuF4wTzcSLt62dVhUlflzLM1UjHxjAAI0SKKgnWkVagsVfEBjhudSj9ZJMeY6GjBGcd6jiysKrV4qq1dEdsVGY4OJw8akojKJOHk2PLlkiEc7KpcFV"]

def triple_2_4_16_193 (d : ℕ) (hd : 193 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 193
    (checked_triple 2 4 16 193 triple_2_4_16_193Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_197Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 197 192 192 [
    "9K0GNEVUrQKd8O1LtabVt+Xe+M8fk+QeixlSQN6CoCkgkoBgMIxwItYBaOYfXiywMO4JU2hgn+oS3tXt56RQnl2EjIKVRkVSI1Kaa9TXpSHgEjrlUO3qwYbEi0Jm512swsTjrxwH92Qs7coow0yUiGZVoGFWm2JwOBaqm2XGKOVA5eHPKyCNhRAstN6c5s1SrcyShijunFlnaR2rnkqn/BKWw24AdGcDlODTIFSBCKqHjg1J9OJSFtJT/MVu1M1IRE0jrOyIvJkoS8xZw4xGwwImJRAjCdKmB0QMlQ0r6Ukp6UiVuISH56iGU24KYuKZAoCRqlRRAIxsvtwXuArVpNMNotKldC8uoubcchVfgU5rdwlZKMTaYQhoTBcdr8IJgxCHjcHOlZopb4kjqlzAglmIvpSOn5GlexAXK9WfGuFHEkUMTZZaGMKo4llSLdrGrJXl5EqN39HTf0gXDNEBGVXmtxRYUIAXQk0nhKFYESntRl5TEkRoAVxnDljBIlTU"]

def triple_2_4_16_197 (d : ℕ) (hd : 197 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 197
    (checked_triple 2 4 16 197 triple_2_4_16_197Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_211Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 211 192 192 [
    "BBLFPl4cA8KbYQGMahHbIeLnnI3X4AQeCgmw7wALlSjguUgeVk1nQKkxHxVFQbiPJsazs81T0QzT0Bsp+cQJU6pfRc2pFnbatiqrQ5QfC9RVwQFj6URkkphZrQFu9FRF6EJISAmw3QIpSAEqrRjooYnJM+ZYfSUQDK2g5cLcxiUmfpope2jJkOhcR3cYPQMFUVbg+AMugVmfwyshksVg+KkOBJ4LC8R0PuYQV1hdIWQbKWaRIN4IOuTqmATsBpWaSZ0q1QJwAgkzjuwcfYrzWijbFKcFjBAtPPgIdt7ectWcwkXSr4MaDVUjb5CFf2Hsel1QZ9DKr1CP7B9QoClbAHxzup3aS6ze9eIJcBKwRyYTGqKqR7k0AoadRtqMDCVoc+qCAsGFAWsunVDkHhGOCiqrMeZVSQUbZ1o0vNTssoGafSJHr4nD9xhUChlVFYizDlpzms7JGX8zRNJwf23kKIrtJJpUSrVAiQSS/sFmPe2MOexRviCWMyUFAvbEJ5ZN"]

def triple_2_4_16_211 (d : ℕ) (hd : 211 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 211
    (checked_triple 2 4 16 211 triple_2_4_16_211Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_223Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 223 192 192 [
    "s1JscPmxyIrheJGae7DoZRSpGvcLUu8iQLZrEGcDmqUmK7qSvObSIRTKDczXO8aup2Afes0lD51Gl6mxoyNhdX1EmmpzK13GGJIyRzZ34MxxUipscTEVCG0OSMz1YEtd6ddlDDlMfsR2InyuM/LyLdBlt6ytK5jn7CiUArYCwInlZephUTWkWdJQ2a9biuSsRojJwBVDmYl3c97D21NuJMXEDUV3MMRuTb4G+Y4f04XQnZVpGUJydPanJya23tdsIQoXGkhM7plsjsxDCMmftcJdygShWiCqeoJZ2yTxytkmT9zVSyLZk0x0w8YJq2np768SUQX3pSpPO+DEPPIOPrqYTU9XFhDrNJniMKa2QPSy2MseMpyMmxIM9gUgSSBHRcMJ1Q3rbcSiNmdDeqMfWuSzV1tlpQyYY4q0G2KzdNIcL0YJbdtK1ihZfKrvu4Yloq0Qt17H1KLNvlZNei3f9YzZuVUAZb2EGwpYAzJMFD6T8QbHcXyeB4RIrk4A0IwF"]

def triple_2_4_16_223 (d : ℕ) (hd : 223 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 223
    (checked_triple 2 4 16 223 triple_2_4_16_223Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_227Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 227 192 192 [
    "WMEBldYiSf2PNjhd7hoNkp3kIi8jCgXzE/V36edVxtdJ5VJ246licVSjjGBFHPraFWinEPmyLNWfm6HSAblNgVsmJ1JPPBJAVHxxEAsFcbJGgqCVXWSbxKSBuiohryGz2smskMdoA9zE0eSUL423B81iOqdhHOopuCVIwC0xJAh2P7FH2EkO5NHpnIJADg2Yez1K4u8WjAKJy58Jv2JI/R31P7yC0OnoI3EaYtNKZY7gJHmufjKAQWpzewGexwtU4212ZgLtiURZsMr2Qb7dbINo2aDqfbNL+UCDShROBARQryISAw6EVBYIg8alBvWRaOBMqqoKzU3ygIK3BQhpPm1tJ3mElOr1JsRyLv3eAY4W86k2OZXPQlBh/WDPC8yZq2GoTzVSDRdZNsKwEercjE+mO3raZuQiep1BbWj3GCVMNWjCKMgOZ1h3G/w2Yi8EUsZvehQCgB0gVqpySSFzEmqBKwMbJijk/t0r3SwzlhIMNEkhC8IAbeCfU36pZVnu"]

def triple_2_4_16_227 (d : ℕ) (hd : 227 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 227
    (checked_triple 2 4 16 227 triple_2_4_16_227Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_229Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 229 192 192 [
    "OcsAevd2ETUk7ComOdhKX3Zqr58XlMnbC3goUhJ0xFwRdV546pwBNhEjRY2xtKyro0SXk3dpSKlq3WnA5CQ4LU3zmkL3/+aDOjYlS7LAPTsg1pzreKXZXVhVL31WZz6gv1xA9sqCevBOmWsGbNqLD3ac/6VfHPI5baKbmMB2E25JHrg3DH7NEMF418HCg1RgUIqmdwTzgSlGTIdgedI5+KzCeDbHajotVIrI7Wijw20Vcr7qW4paIYAbp5VSnUleKzT4OQBGC1FqUpslJdbkcAJeP4yJbSeCGtsh9opKDM+HjiJIZwhdgAcdNCmzU4NpQbZSe5V0kOlI+IQAi9CVHZFWcEpnhMNuQ0p1Q20qhGcBzcIcdzHw3CCgOktEiYtMZu7xHKkwWK6Ek0FHPKqBi4UsiGAarRDtrmFKG5JP9cNtAML1ttaaS7lQ6lQIe9yfNtYbq0tqaMs3VDAkaYFybwcb21IZ4FqioxI1VAmnNy0R3hYHabJshL+r+YrTfhEq"]

def triple_2_4_16_229 (d : ℕ) (hd : 229 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 229
    (checked_triple 2 4 16 229 triple_2_4_16_229Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_233Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 233 192 192 [
    "CBhv8M5MPAiiVEbHQurMIudgPZRznVewJo8gU/0FVj1kna5jo8G3HvJHLStObpKl2GwkhZMSlrFaKMM2cHQ1sa0Hjpsln46kMjKJiqge/Quynb8GCk2vpgsrIMIA96MF2xnWhxEbAYJGcrRuePFbThjtGuAOAhiQshMWq5wkl63O8RKxYuhRf/hstd3FpMLXZeaK1WhEUv2NG7buqdjtkZzB5gIGAP4VLFFI+WQTA57EeOOuMqWoZpTH+EydGj8PmlsVxx6gLnqv/C3ryyVhCzB0L1LObgAUX7Dzqs0uokTjElWrfgyxtaUXz+5BC8JXeWbW4a7jYUtYRdgWaaRcC64CNxpyAkz1kyS5s4HA4oYzhMCsvKOGkWZB/CunNdqU6p0Eql1fEyhKfnEvkcukSMSONhGKgGDDdV9AnGRMn84O98tq/uZxvBb4e5gbtuFk78rWS3QY3g5kjicOCZTbN4ccYVa3JOTSPxU2KKnTJr4aaOQjjSLJIxsZKTWOGWYV"]

def triple_2_4_16_233 (d : ℕ) (hd : 233 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 233
    (checked_triple 2 4 16 233 triple_2_4_16_233Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_239Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 239 192 192 [
    "Lny3ZlFdwJS5aGhUVl1IwcMyjcWR+mKxaUEq8wwHrUzqMfzkeItBpbXETkaRU1kRJJ6IQN2Sp0iJUa4mgvMir6XwgP7QH9sJuYi0fRcr08wQPzGwfB1kOASzxeQ4Gcr1I4KphB2Ic9dngNRJlrhDoeAnJN2J806bJCh5EiG2GMT1ZfbqHIXXP0qaMKO1C0ldVAmq3oXycmVrivAM3JXICYpeLPcFo15Gjp9HTxX4BLCvCOdLa6mDInX5dmlKCwYdJ1JI90zBPsKFq28SF1TqPClTpGSZixoV7Wmj3ddsZWYKRG8Q+gkEztyQFODABjrkOcUHRSgLGLVnOHSsnTgmk67NKktNW2t4fD0UokaG04ywM4ZHtvTTLD4FINpar4nNUPqJZ2gm4GyZsuGCX7ATRVHeursr4wOr3+V4B4bSttXWd5IbCdTSBSYpIHtEgvh16IlfJ2VgvSim0BSQmhLB0RqsSYRb7miaGJIaOF7BX4dku6QYiiL6LuTBpsk2unaP"]

def triple_2_4_16_239 (d : ℕ) (hd : 239 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 239
    (checked_triple 2 4 16 239 triple_2_4_16_239Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_241Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 241 192 192 [
    "vVtXdUdAx55nNe1MKaqtGUIMUOxMnuyq6gepCnano1+FMNVjhW9lUd+4iIVErjbcmC4u31QIv7+k/Up6QICKRr04iigZ1mEqLYJ6H7kLgowJygSrowK6jKr5ydihS/envJZb8ZBrSDYrE/RfvIeNcqntYhbbu4r7c2rhy4RXToqtrkCCXhuR4c8tEiNG+q8Qul1qHJgj2lIaR6oxupKnBKQROketeq2aBy4jgqgy1hueUvYkv53fDRjlrJo3iYoFUgTN3iz7PYKpIP0iObpdljdk6u8iUuJj9JBmeBJqhgQ6JXLVfQj0ku2uCJXiH1G6kJy7oug5J1Cb11L3evgaW3UiWyXFjvMPQkXWCkUqq9SO0yNH5tUaKENGIAKb0ZZvjaHaROhpDA/XJ0gzPxEojxAi0Nm4p3qeRwZy6U4tVqNZtwjG2KbfnaZqNRz7rBhTD9irm72NEdHAGTyHn6LOOBvVqTgHiy7Q4saMhyOj+0HtHODMBJbOXdtpDBrgg7q5"]

def triple_2_4_16_241 (d : ℕ) (hd : 241 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 241
    (checked_triple 2 4 16 241 triple_2_4_16_241Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_16_251Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 16] 251 192 192 [
    "uBUEsvwkE9HH+0aN2X/jpCttTrS05/Rou5VH1xH1DGNLIVG8Hqqaf+sBXQfNCiBzx+xBiYyMfT8aH4qe3Knwq+Vadp43P2krZESbyZJNm84dFFLkZkiX6l2htAbZNpdXsqWV0/esrc+f6ffhbfGcWcWpdv11o8Y9E+nweJPgSU/RIQUcebEmZ4aIhtwi53r6M0XntxCWz8bMThX8NQUa4UTzE6ZJzL+k9Vb+tEpNdQHODq1kbOvgdzTS1eYQoGr5gsX2eUO0zh/w/xZkKwA2kaliQdKVE0Ltf8TwRMgTwTV4mhuU8ykEyOu8PUTpPU4qFZtkPwVn3uNYcFhHZbFCf4xY4EcEDS9ce7KeTQwSexwE6XGyhyu3VWkp/sOTMF/mbdXVdAXpFurfOKDZs/xnbnFwm2kQdlmYh4KLnQQf0tX1yXkD6+XawayJLVay3wj+yIciaX4xmDQodmHj4ao+KP2F5y6aEoIN/MSAnVD4vF8384MNwQguP0dWjoTXnWCi"]

def triple_2_4_16_251 (d : ℕ) (hd : 251 ∣ d) : Entry 2 4 :=
  sieveEntry 16 d 251
    (checked_triple 2 4 16 251 triple_2_4_16_251Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_17_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 17] 17 188 188 [
    "QAAAAAAAAAAAAACAAAAAAAAAAAAAoAAAAAAAAAAAAA4AAAAAAAAAAAAAACAAAAAAAAAAAAgCAAAAAAAAAAAAALAAAAAAAAAAAAAWAAAAAAAAAAAAAgAAAAAAAAAAAAAYBAAAAAAAAAAAAgBAAAAAAAAAAAAA2AAAAAAAAAAAAAgHAAAAAAAAAAAAABAAAAAAAAAAAAAgAAAAAAAAAAAAAwAAAAAAAAAAAAAgAAAAAAAAAAAAAgBAAAAAAAAAAAAgDAAAAAAAAAAAAACAAAAAAAAAAAAAeAAAAAAAAAAAAA4AAAAAAAAAAAAAYB"]

def triple_2_4_17_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 17 d 17
    (checked_triple 2 4 17 17 triple_2_4_17_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_17_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 17] 19 204 204 [
    "qkBVImWbNOSUMCNlTZFcqgDuAI5QKlLX71iDEJWKq0YEDCDL1CFwCeEF1CoWB27JOxCi4AuiERWsUA9iGJCYkFBLqamIpJEuSSxcgHhETiwpxgABIAOi2JhGSADNUEh5IAsDrEcql6BTiTLJdISyEWCWIBKDkkwGlyzkCso7cigwZkWHGD2KiBhYOpSCGVyoyABDRTAIL4adSSo01enkBNQugSoar1YIQJJAFZB3T2CqxpEiyHC1Umg5oSFDKeehhI2gpFosOrhBeGSwCmYEyItgIDAdKL55ter1DlIRCwFJmkkVkkyBYYGyooYvYBmIyWqAOonK2QnjAWStAzYC"]

def triple_2_4_17_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 17 d 19
    (checked_triple 2 4 17 19 triple_2_4_17_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 7 216 216 [
    "0M1L2mmedLKLlVxDbbJKGUYwmKpBklDKuMxQkTWOzucwwp2KouiphzKQliNlNARgKxZKTYqoCR0ZzJJ0bltuVSEbVhbBkeTKMgNDQhAgAoUUQuUpSyyKMprp0cVBJJTJjxsEmA2YVWqkrOJ0jGSgSRzmCOFUdkALZJOlkAmjaTKMFCDEkgjSckeG1lgNYsZtxeFCNASDtUyedoZCwrAoAI11"]

def triple_2_4_18_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 7
    (checked_triple 2 4 18 7 triple_2_4_18_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 11 216 216 [
    "hkGhaGjUHEoOmZYQYmjBkoCFxZ6kJIESXZECJYpZgESAoV0FAMHlYAxhaMkSFaiezJHKRMIpoJjGzF2kDdZeHAUIVRnSRVKY4cDG1dFVEGXBxJgZzABlhq4UFhUIwoWFyZkQxJCp2lCMECII6R6YCl1FIkmUqqWOGRlCzJ3kFcAUIOSWSYkqSilVBZGgEpleJqVSyFyY1YQdRe5gJEHEhBRoEZiMXFieoKxpDAVV4MSazl1dXZAqzE5QwAWRWGScKkXS5YEVTeZpAZ4UqgpmloaaoEKQ5BHo"]

def triple_2_4_18_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 11
    (checked_triple 2 4 18 11 triple_2_4_18_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 13 216 216 [
    "7pUuTSoy1mFahKHfcRHJlKgZMYzKITYkEA7gJqXSEShMLX4mLebBVaqFEB2tJHsB0UmKUOEaKu6dLUXyriYOUEBkkQFSQQMn4GMQFCrtktkQldAGHgRY0oQJkRzo5slGqorMVskecKVxRYMSFbFSHWqJDhjGrlswyUcljlQE6C0RbJkyLOawUuKP5I5M8JHZHD0URiIgRhzkntrpSAyVYZJUSN7W8U1mXRzp1mMG7xUWJmGGUiIpKt2JIvZE5GkBSu7msFMPruVhSFEaIjBXkFLOnwEdmpXu"]

def triple_2_4_18_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 13
    (checked_triple 2 4 18 13 triple_2_4_18_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 17 216 216 [
    "KHsIEIEZIaqF6BGwkw1ELAUwAFSpAHmCMwEr0BsMACB0Ih2whAtjhMAwxqgIvgCeGKGb9GEggFWKBBQcGxKUWEGIpQhFjADOE6kgpnDlKKmZkcP3B0AGyodEj3YkKOIgtaQ3xFEGnpALOlRoItGcVIIizIYl3LpasgSxcJiAYYOT4QMMYLQMPj40ahQa1QOWgAWCYzgaMgopAn05IWQhhJKuApQIL4ChcCzIASvRKQGgzR4WAA59gr1BxMlwxwONFpJWvzBZQpAQIYszbBBLD8BVDSToCKjRhegDrMQG1SAKr3BUcQwb0ek1bMaGH08CnwzAJuQhoItnyBXmQgwELEjtUkHE4WKHq8crkA9c"]

def triple_2_4_18_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 17
    (checked_triple 2 4 18 17 triple_2_4_18_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 29 216 216 [
    "AexBNqmIspT4TP5o7awp8TmUNUsSRvr4JSqBhImbuJ+lMGLztHbutCp50gqTKlMqrvS4uJjJ38aLIoOLt9NwNw6dBEiqisrMVdgdCxOuWuEJiQSmFZkgWGzNWlF6YRDrYCEMudww9KWd01KqaFB4qw64SdH4qG5olGFoKwsFNCamTFQmljcwBxMojpReTkUN3QFN25KkiHqCjSVKJZHOW/qQRkCVMHaZru0UiCoRAAYsl7dIv3bMhhgRHoCc04u6TkEnOOCwxPMYTZQQNjFbjQq4xlbRGlbgphroWLIPJ58S85GVfSFluKjACVtItwduw6FmhSl7IYQTCPaRCMbnM0EgZVhM3cwrF7y6kdvi"]

def triple_2_4_18_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 29
    (checked_triple 2 4 18 29 triple_2_4_18_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 31 216 216 [
    "Mp2H477Wsc8A3XNWEL1CWOhKRG+joRtj2RX6VBnUzoAKz6ht2Avcw4clOaTJEoXGba0aUTaBCT2pdf619o6tf5zEwcnOvqvptg/o09Y7zOInGYbkT7nA87UMz5NwlJIDZeDkClORlQGA0rqF05EPG9YG4SbT+1HXeX7GxyENljaqd6F1prz8ItS0NIIanGmuRQny3pV6Sz1qfTT4qezj/IralxAiFMaQmPc492GcLkn5h/VnYywVLrVyMFrIseumh+KdKhIJs8+LVcEh8WSv6Go8LjrlobqZesnZIrBQpgKIld9d0WQU7mNFayLZyEkiQck7oYPoMfzMgUTmIBeUQcicm2VdNOyK1A9FDOkh"]

def triple_2_4_18_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 31
    (checked_triple 2 4 18 31 triple_2_4_18_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 37 216 216 [
    "fHMIFhUWeBiOTRBVVMOQEfUJgWHGZEAjJfQceKEjYNJEfgJXPVRGYiKTIKiQAWDAAehCgWAGaOBBAcfgVMUUUNJPUjETHVkdgcBSEbOLIFeaRbFfcFIgeGOMjbEkOCDQKNUbYOUVcjdSeJJbChVLANZgkehadbRcLBkRWEIKEhAOCGdiBJDjZTMVaCNhFJAdYQfjXCJSFTRjOHgDUEUKFjAUNXNVbIieOjGJkDjggNJFdMiTKeXZYdAETMFSBaSJGbNPDGfJFBkPQgjJFEAGUQDNIUOIgPULTkTKIWfgXeeNffGbXfSFZRgEFNKMTMjfJIkKNdIILZgFTDIUYYBLXMReLjOjeXAFVXaJdZPgUCkFeFThYfCQcVEVkUccfRNeMJghTBYeXMRVGJfIYkMCQOAEZdDBHkOcQJKBePVRbjbgQBAb"]

def triple_2_4_18_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 37
    (checked_triple 2 4 18 37 triple_2_4_18_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 41 216 216 [
    "WXbRkWVKUWgOMTNRAhaEhkkTAJnkNZmoKkcEYOlhZXcldMnBgKmcXlDcKZiJMnOLbNZWJVKCGUGVKYGlKZncNYBlTPkMOfenZSPfCVTUBLfZQhSNDKfCabdMBRETSJCnkcGaBISFSEnYiWBALJJgfbZIhXnFYAldBQoJGKRGjCHTjYPdLBPHmVPPUHPePWMOkcLoElfABGTglLHnjfGlJBBKnkcHKmoVBmSNRDPHAQehQKKDAXEKPgGCVKahcDXeLeYJaLoYLbkokoNKMLidRJVnfiJXghXjhHdghSJNmjGJLUXTXjDZLNAaNZbJIKUCoTKLdhOnoUkBgilXhMCLfdjbDBHeiQjkQkDBldnORhRWEnHeTfNgYcNFYdLQnBfdoKYJmTTCYVObWKNNfRNaNejiXbPVnCFAUmLZCPRBDFmCQUUk"]

def triple_2_4_18_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 41
    (checked_triple 2 4 18 41 triple_2_4_18_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 43 216 216 [
    "KZJmoiNUBcEQqfaVHnpXAfNjBbWimhigRFpHTbYBgcKHCAVKndBNGCcUefKVYLaKZgVCTjiClYeZFJfNqlXOkARYZYnOBEfKfnHYnqCmDAVpYZXjdEcicJfDonmBmphDimKpFqHChRbMedlOZhiQYTjDDGLCALUCaBchhNTKZBWXgGlHKYVZLBCTXMHPNVVNQRMYOBAAepZghYZfAKJQCWKDYkZKGSRDpejLCYiBdIEoAYRQpgqSKUSWJhEdISCSiXOjjRcCMhXTDMmoadOhiqgQFqEBidHRQWeKnnLlnadWPBdMYqAfLPSPaFVCqRmJQaAodCllZYEOcVSZpHmqJGEpBhigJfgXGDCAOGbRqIEoUlNbhSlMQhCXBWdFjNlbqCOpbHMioKVMQVqMKlSOPLLPjNlfkVAAcBJbFfJGAmRjqgmU"]

def triple_2_4_18_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 43
    (checked_triple 2 4 18 43 triple_2_4_18_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 53 216 216 [
    "QCVlCWnazucNvdzcYlYLYfhxtGRfeooXIXzqTPUPlqmHBTGOcncptUphqYxvYCRLaiHUPyJCv0UwUscshokVtIPb0wtQILobQUuC0pFjOSvnWhkEaaCjmvyKpHxcqZESaTJsq0DP0uGRDFwAyaRQOXlenRSpDWhCXvLNOpJBOARiHbZZUbWf0jDppoWNugumnOUwcIUns0vDuMTGnvzRnGNfWxLgxJcBEOybMwEyFgFfFsoIQpTsuaaHlHEWEPjiYohpGrjaVSFSaYixgojclZENRBfyIweYCMzaRnHmLIyeeoJrhlvfCuuYddKyDzgeuEuxKlOTsNietVnIzbjmNskfXOkfhAsSxATuNpjoUwMeYdJFAylsLDevrLpGlFQdnMlqJHMfdTCqbJZGGhqUeleiHurdnxrHfbDZevRyHDBSHyUL"]

def triple_2_4_18_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 53
    (checked_triple 2 4 18 53 triple_2_4_18_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 59 216 216 [
    "JHjleswR3nYudAORaftRikYRHqIVa4ldWzV0tIqHeJIjv6G6cDUAuVqMt2Nsxy3BJgrmKMo3zXnGFT5hTVsFfQcTxIUpce2MPmgEC6zzHy6CbDYzBePgItUdeamrnKF4FIUwfaiqzjXNuULA2dhUpRjeZARHYIkc3kkHBBjlKzbLEo0hVvsCtQT5YpoSVxzsZEPzYxav0X01VD0qfDvcOCNaqtws6eWZIoLaBAfZH4cZyuLZtirRHGsBPQROzPMP4qcnoXK2F1WyoLfaKr3VzbjgL6VbBqibVVNfVKvwKrp5xKymm2DPo6dYYN0hllNqglBhkPRiJf2Bp4M4wmCjwcQWzxozbzyYJvmvmt1RCPl3lMWCmxNLNA4lafIOW0FFQHJHdqVphIyZHzUBvJnyTFElR5WEvFuGhShDTchmOcGt06Xu"]

def triple_2_4_18_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 59
    (checked_triple 2 4 18 59 triple_2_4_18_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 61 216 216 [
    "8GTUdFNbKDbNcYvcU8peMt2ykE7LpVBLq5xPki4kHn8DVLBwVFSS8wtZQnhZtIMmZUCKJf2slTGw2fdowOSn2z85Qo36jfnwZDJCDXTBaTJOm4gb64JPhhL23J2XoBXSpaahSRFBZGPXOg3L8kpl8mxOqsUR8j0k6XFmhdpyvFVXrWDTYRGexf0AuowXNmJqplLOREV2jX2KBSQO5O3iyu4VDxXVDzjHp3HjFNcFVCoBlgOWy1EnoT7nmIYf2e4f1YLIobMjdQUjsezNqvX3KdtCwMQDYvL7TZIq1fE4liFJ2oz8RWxuwTEF1Kylne1HYHQJ1MSY13XMZdSNavLw8kgcCAOAX528Ff2XxhnSZPjr6tBT1Q8DLyu5xXxjxnDuIukhFDX3mH1GGPjAmplTYqaoKMZ2W7UiNTi4e012C2DskmhU"]

def triple_2_4_18_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 61
    (checked_triple 2 4 18 61 triple_2_4_18_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_67Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 67 216 216 [
    "q0NjwPPZcNwnBZC0tbAJTCW0ZDFOGSFIjHIe2IUBhTl6szUhB1K9qEQQ3AY62DfDUUxQsLVq5qgiaBUJolJLbMgBoQPxYwxBAYoKpAXubgI5y2DOJiQ4hJOrWYSBPXO2A8GHFKqRwFMFVqgZHpV2y8axHAOQM7hECyCgqFiGoiAUIgIcyERhrSGEBx3IMR45SUkM/AmjjvR4SchjkOs2hKFMC7Ew4joIAqo6iBe7MFR4AKic0ZEhT+s4rTDGzkAaHiDRU1TxNR/kApnPd/aloxmF3oFMyhRHaI41Ocaa1QlBE+UwpRMCQIdhxmd1GsyxlVBCaCjqdgIUAQPNjuxh1FFlqBD2ICBqBB4Kgl69SgqEm2QrmPdzKJaFJCBCxJnFIRyw7BHNx08zwMhnwhIiMeU4EyyBYtEUrRuKFyMB1udDUUSzCQAJIanFYRQ0LGnUkiJqCqbimF5BhPtI8qxqgEE2TisMAu4yCwSEglREocy4NBSQHkwRayme"]

def triple_2_4_18_67 (d : ℕ) (hd : 67 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 67
    (checked_triple 2 4 18 67 triple_2_4_18_67Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_71Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 71 216 216 [
    "ruFoRHb1KBB2tEsSxrClCDO9THIQ0OwKTLQhWUJImKmIS5VmMOyQJTwfA6oDolUuQEgYsMr2lozKi5IightLEfo5EqF4GBzjsHaM4oIKCN4Mq1sEJix5SHEoytLjBb6qA8yKOImRZiQb+kp6iPip8h7FLTEhtTIxEYAAhIthS4ZsImJDDQEAHRCnpBHPSBWZ7ULLFHwj4hZfeRaRwGfMIEYCfk0YwzIhQmh4EhEVEhzEKVEd9gSABBx1Ryta5AVsVDRkIeyFoa24ZpzneBBCRzhDmyZrCtDFi1hxlOkMuZ4LJseYSVhZl8ZMgEUmS5RnuR9GO5WGMUYExSsUYOBZTxLhE5SguQSwko1iWRoxCTvOfOtgzgebsArnmZQCkADsD92xS2niDTJannWNAkTCCLEosoynRWMCBSKf1wRIUlNlmtyTlY26JcRLf4g1xWtPFTgLXIGOIuAmuFUIa60HU10REnET/UMESxPZsti2MZlgxp3IjDWVxHiE"]

def triple_2_4_18_71 (d : ℕ) (hd : 71 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 71
    (checked_triple 2 4 18 71 triple_2_4_18_71Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_73Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 73 216 216 [
    "RAOioHHP6wAxuZzsQ5xvFM8sSyiOHHUS1oXFTECXkjaQEsCGele9YWuTra4jzrF6WEsGENIDBknAFZ4RBwuT/KYM4QVg0h7lGd4QtiGxJB/A02Acdiwh4kEXeBk4lLEvkj2ANAkk5DGLiiQkhQWqGqgGMeEDe7TmDh2k7BGPzChwTKFHM2q0tOa8so4xB1Y5xCRWXOZIiNEYukh0IWFsUZURQkEEC5DMuAayxjLOCqI1iKuiFZ3iQ2cszWOZokMQRjWreELHHWs6EaFlZxawr0sHEGi03AaIudQ0JCaoYZ2sVMSQkxDFCA9wzkD3I8LlxZKIChQvNCPIZ0NNv8UwxthISY7yGDAIUD3IeARs73DZloMkBFX/iNBxoR+2wpxCj2OGD4OCL2IqkuOvKmZolJDFpAWBILW4SDRKEQkShlZGd9KCGXhiVECEdYWR0jMkHF6wRuOqOpg0AOi8pZigc3QSpUneySZTYnMCJQEyHNyYw5wHKuEewFCY"]

def triple_2_4_18_73 (d : ℕ) (hd : 73 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 73
    (checked_triple 2 4 18 73 triple_2_4_18_73Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_79Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 79 216 216 [
    "EiNhwyU7kUQ0pTv4FSnOhhGghAgCrw44BkYO59AQEKEwwIxuXDc0D4kJI1BUlvBBNtxGgJTS2YwhXAG+hIveecaQZIO58pyooFIkMsDukJg0JwRTxA8KHifJVd8kAi6ooT1gjAE6BnBiOkgcHSM/OtjTwB5cBcnhJck5ZYtkLhYzQrR2OBZ2BjoatQRlkU2xgAyWrQIrCMCzGO4BHLcOScBkUB2dy4rNMytQjMfoWZiGtVPYxp3kRIB1bTBDI5l6ICmoWVcRgAAN1QlKNNS+5IgiI/ML2LeCMFDQrT3QqrFOdK1Bh2qV/OhDwJX2MiQEgKbUysBiG540RpDCuEFK0rcFggrniInQpL4QHpYqiIQi5cN5AygacVypNb3YVLZIShKcRACGcSIyhthcSyQUiEXW6xBIVCy4hylQ3uEL5Hhk28pAhjHV2qCggeqBSGEehQNYhyQHMRZnRlBJ0S0xJnUQhFENJXISoNY7kwrWNJgyFMhHLr+lQTJm"]

def triple_2_4_18_79 (d : ℕ) (hd : 79 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 79
    (checked_triple 2 4 18 79 triple_2_4_18_79Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_83Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 83 216 216 [
    "QlFrZUSjkCjiRff40B2yHPqkDnOo7clLiCK5gYcVgQ2URypvfxwQZnlfPAcy1uTWg68HjahCNCSnA+aQQkzZKDG7wuWRxpaZiABq8IQodM5wsmoi2Kmb0tOAMV0EyhPLSY0ohksk7oicWMY4TIYv89YZTO3yRBwKkXgxUmAgEEtJBHnO2sTgUDYqIDCoRBkEV5MGHCEhwTfDL+D3TmvkpK5uOmUuCZ0KSkoSYxFJnM6lJdiwxa1nGvCWgBNOHESkBhFNEYclGVV2kxIka1SRzmMDwUSL2vV0mpBa0IGhBUkMfLOFZGiUMsdDGUO+K8JITkekKS4JHLkANDKZmKwkXEZze8a5hcAhZLhTmQpQEWOh7capzBYFwtC5zO2shr0qZEe4ySucV6NKpnYGdkbWrS9CFL1ElmYkyzFKIlpsjGWQ8d7IKJGiFRXtRfUQShNaId0MVog3Q+YotkS05rAjNAdR5VgPKV6T2BSFAhRCQbCv1jimRSScqZui"]

def triple_2_4_18_83 (d : ℕ) (hd : 83 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 83
    (checked_triple 2 4 18 83 triple_2_4_18_83Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_18_89Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 18] 89 216 216 [
    "QstDiAAyQYzwxiXUNl6mbUkxSzgDFOkD1uqKghyXxiJ/AbZQFDbFyZSSqsI7RQCqUV9FBFaeFYnhcQqNsE1TLm9sXsHQSW8J2QBNRwKJfrqJz4lac2sDbFWJwSxlCJww1YoOeLnNiKrM9k8bBmKOJiCownPuwpayQccS9HMrRH0q1DowiSi2GrLfZhjiqVfUFJlTLklpFSC/gm8BWIOL+aQBdpmMc0oRi4gtAwie44oaEqRWBlhBBJCYNHGp6MyLXVAOTasJJUrKwQxIixcGo00lPXCMBPEFlmwGKU5cipGqiWwp86DECu14ZnTOQqoYxURwVy51rXKpREUXQM6U0iBlaBzSDKuAlkUyfN5ojBiNGutUKKbMHsz5VFHvt4akMUQ0o2EZ3YRhoKCzscrqyGOSBC2yWeaM4QmHjAFUZSakIFLhwopi1E6ujgCCJ2BK4kcR0OAWkVoQRlyUUZlKeYGtYzmNIX2SVOFKXKVApXkuEbqVsoY5CSTY"]

def triple_2_4_18_89 (d : ℕ) (hd : 89 ∣ d) : Entry 2 4 :=
  sieveEntry 18 d 89
    (checked_triple 2 4 18 89 triple_2_4_18_89Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_19_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 19] 19 191 191 [
    "PAAAAAAAAAAAAAAgHAAAAAAAAAAAAAAwCAAAAAAAAAAAAAAABAAAAAAAAAAAAAAsAAAAAAAAAAAAAAAcAAAAAAAAAAAAAAAEAAAAAAAAAAAAAAgGAAAAAAAAAAAAAAQCAAAAAAAAAAAAAAQAAAAAAAAAAAAAAAQSAAAAAAAAAAAAAAAIAAAAAAAAAAAAAAgGAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQBAAAAAAAAAAAAAAoAAAAAAAAAAAAAAAkAAAAAAAAAAAAAAAFAAAAAAAAAAAAAAgEAAAAAAAAAAAAAAgEAAAAAAAAAAAAAAIC"]

def triple_2_4_19_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 19 d 19
    (checked_triple 2 4 19 19 triple_2_4_19_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 11 240 240 [
    "4cBUiqaUGMUZnCURmlBEhhjh4BGk5cllhITeyg2FBoCMGahoqkXGCJZADmHWAaaSBeTlBmThYcliwEgi6Nne6kYVRJIeWgGJKgjcEAgGnO4IlSylZIlexpTOgaDMHORhZU5YCmqSKVVIEWWo0VHMWaRZlKBSEYmpXhJEnISGKUTooATMqSJkpalaGCaMZgjgCMngGgoIpRSOno1AYUQJglBATlYApCQAhFxFXJocYO3ogdhUnKjoiikmQUVKFiRIXIFUiUUZmJpcgWAFyNAgWogBQOiVnkUhZehOlFmlWOTp5NYZpMCQYg1gjp1lJgIa"]

def triple_2_4_20_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 11
    (checked_triple 2 4 20 11 triple_2_4_20_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 13 240 240 [
    "EyDFWqkRWURuDlwxzOxFYVzG1dERkOxJyZbC5ALOLc2AXdLs1QUAqiyGwpLuFgDYLiCz3ZqlRNbIyYmNEKCohkxspZRSDVUKBvMgDd6RVh3WhUAqFXUsHTkU4VCq8dZZKUmqMl4uyQVu3iJMJsDGVp6FTOguWg4emKXtBaVUxOLSXhALHdLv6MHtDzlw5RXwYOhmxM8SHoFiArwpHdmQhkIJlQ5yHJhaBlZFKtGMrMnqHXzdIcTc5V5hBpUkFVJCGs2FskDkQmkIoc0kQtZojereElkVBZ7p1q7MVJZEctkETkCUCEVaEh4YlUAGqlZM"]

def triple_2_4_20_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 13
    (checked_triple 2 4 20 13 triple_2_4_20_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 17 240 240 [
    "GlpgWpwqcWFnoEYC3KVKB2a1MMIctItV5UgjzBEKkHbheDCDtUNUZ1EnQSsMhmR4IA2jsYLnwdKlDQAEQXYMSAzp0IvQodEjlDyIIoTEKCEA8AoHMsUIy6ogMV6RQo2pIAgXDhaO1BBPKGg8IQT7lcwxDoehQ61GGmyxAtCjhCG3TJKKGUVMAlAUeQlaleqHg0Styw9IGX5EYwH7MYHT78UNDDeOPFjhKKhgxSI2ZAaEQ50GwAU8gDjhQSPIJRgqyz8SBxC+AkC4gWFBg4KthqYagwQBEG3QtShBCKMq3plAQiAkcpWT0OjXaUMKIclSBCKtcoSCOCMVIwQPSi5COoSBQuhYZUuCQVYAjDKWqB65cA1a1QOVgBNsViZcAGEYCJGbQCsA4JICzRFe"]

def triple_2_4_20_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 17
    (checked_triple 2 4 20 17 triple_2_4_20_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 19 240 240 [
    "IwqpKiIjlKFWhVcR46YeFSQCUGSiEKgGAQQyIUVIBwiMURRoBDRASAVMEqVeyWCcSJBR1Ao2R+QBTC0koVaFVjzhIWuRy1MIWMFUJIJKOgn7cCAR5JAlVSwON0CBGoQU5grjTVKSnJFNH2yUGOhKUglhYwAPV5EMkjb8Wr1DoiyDEkEMJ8MegkYVGGY4QQFUbQgO2B+eEAkJTPizFSJXylUEDscQpVUAknVYFTAGAEHvEJGAnkUxQjCs5URVkVEqzQRWvXp4CSlAQkFjagUwCT0cEpBSCsoAKMwEKtgL1okYDjrgeF2aUIPRJFTKAphkkh81gJC0FfMoT8WuGDCfvH8RePnTmGsVp4OmBzNAixJkCAgA4CKzCUkN1ygEgikcQwVyEfn3AFXsmZJE"]

def triple_2_4_20_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 19
    (checked_triple 2 4 20 19 triple_2_4_20_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_23Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 23 240 240 [
    "FoBRdv2TGEFGy4QvToKRhgQWcp1AFLBWlJC2grOW1WFuCv0JOPRXlFHlKQFDg6bEmt6MNGuA5YdH0SRYD7hBZxFr9Q2jZZQyXY5Uk67tmwINASFp4QntSDGr03MQDlwDMjxwQaOSihCqsld1cVbb8MQiFRlL5btYslz5EALLsIoxhBGEa0caJVoEQvkxwILm59khXiVqO36YkQKUVnN7ZJPwUloO16U1klQ8waVLxaHB2JOktIwQmHidEJoRohalwAaBDKriEEw7BChZ8ICMVRymLSgaPR1wMdVAjiihD9QGAUJ6oQUy2CnRbEYUA19WxIaSeWTrxcyABSOHE5kGxEcYtIhjWEQDpMpS5TySpQEJWFVcZqTFKCU12giKH5KtmkDlGrmIlQcLyJmC"]

def triple_2_4_20_23 (d : ℕ) (hd : 23 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 23
    (checked_triple 2 4 20 23 triple_2_4_20_23Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 29 240 240 [
    "P5jepusY0qQbRvv0L7erkoIyjgkUeOn5DPfTt6ICImRzNMJXvmVw8dQGjj0wTemre77jXuBs0akz5pdroj0YBbhR3GJMSZ4zcOrvQBUlcA4NRhJrBlLqbzszz6TR15JOD5CNFyMIblHIbSVwSD3hHkc4KolkjAmWOFMFOB8ExyJjNvwJmdQrhHDChCiz9yjgIrPxcpxXALXykBU+Oga30QYSWhxgVcGLwgl1+ePKXJdyGxudF7NlhuiK4ea8TwHpTZNG5CP5gsxsouDOXy5Lzyu4ibsiPYswF0nnA80OZkYSGSxGbrWwSqoDcdSbm5JdFkbMi2qc3kcYoOWmbiLoMbbBbEHLoPC0SGKtjwyKTRyMxNeJfFKtUkiqrsNJuztWr8t1eENHXAXGBD9S"]

def triple_2_4_20_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 29
    (checked_triple 2 4 20 29 triple_2_4_20_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 31 240 240 [
    "ySq1umNsWYn+J1CGjrbg4YDJG13segHNd5WojFKgCVHiEvr6tx2G0FVJCZH1uNrzeSzVup4N0dm7yuMgPCahvggO+IUF4QVNObXke6M8AVGrfY3Dhnsd0hH6k3jo8qy7t2c7iz4PsMNzBkK4kblSH4kWzYrK7Q8uKKvkkRAXSn0oyK6+6WhBw42G0SoEmmIfhZiqIugH7arUgTknWPRSsV6z5gM9Oe5tz0AmG9RlNhpqNHMeZ6rJJkVl/q4mJkLX7bbYBFs21sts5EdYFiqVpHGQgjQe3T6RpHRLazl9+iQN4jHnQ7tZyfmnLimD7sW3jMOjY2N2aSAqEF3Q/xySxcuQDa9isQeyudqEkt3ghz2T2gR0WN1jm6DwiQPB3jg+k2r9uMbYLzP6zsNd"]

def triple_2_4_20_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 31
    (checked_triple 2 4 20 31 triple_2_4_20_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 37 240 240 [
    "JAhHFFXZQNgABdbMXOGIadNMLbajgBGYKcbIFjGSNKKCEQTbRjZEECBaXBWXNcLVLPTUYYefRhPeLXFgXHdJAWijbjCMkcEEPMXKPfNKjUhDMfVLfYEDbUFVjieJhgNaXkDUVTDAKkOZhXRWNOYKDYYVKDiRFRjMMJkMBAZgTKCfFKeMMOdkZedAcXVDJHgLUjZUIQcHVCOQaddWgQCfghZDDdaHFBkLITLHaFWSgXZMAhfPUAIXbbcYFLKAjQUNcJZVWQLNPUWEKjZaRSUVbEZBMRhFJWSfNaHdZcBLKQGhSNAVIKGFJWbbFHQbGKYhaeMZMeiFiiSFZdAMcPeOLEFdRNPIGHODWbIeZJdUHIZPeZJibbffajTOAViOkhgWiEakDdZSbbWBhacGjUKhHJFHELBiLcKiiWeaLXDLfaTYDUGfWYfChZReIkedYEEaVdkDVCGRREYPQSTNhJNPYQacVHGfACDL"]

def triple_2_4_20_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 37
    (checked_triple 2 4 20 37 triple_2_4_20_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 41 240 240 [
    "HgVfBShUeYghIenDenDEPGTZBkJebDYROEnidIWoQMGNdQbPjgoIjOfWPjTlCKcAIjNFQJOOfcJGfNgIQhhlbhOlDZMcODAkSPIXSHHkeGaFNGaIlCReCHfVQeRcFZLNUcZTWJQNboWEacdEnfFLGkafUlHLncYbKSQomBSgEfonkTPoZSKcoNnjdDETOfhheAeAclEXSeSYZVWEKIHNQQIMCYUPklgCoUjhfSZFWmmYAYUZcSoUnFQBWiSQZWEjWEjhLdDgnKXWcjiHNhEOYZmCWMbOUTTNPEmQVQcaOUghSmgXVgUiYLobdaVLHhIaGXXUldHigHWOhXHEDTHDjoPQWDSgXmYWBHOTlkkkZLNaELKcMXhNBhgXGJZfjEbIZbAIlleddbVEbgMaQGkBGmffINcOnbVhKPPBQKhFFnhDYXdJHmXYbaSigagdIKenklROhhljodfNXCZoVfDEFgISeWWdAdfI"]

def triple_2_4_20_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 41
    (checked_triple 2 4 20 41 triple_2_4_20_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 43 240 240 [
    "oUfEVNHZADEiaWJbZXqdafeOUaOCMJCXKNTXqJKpMJmqnYKUYeQCFbhkFZZBdoYbekkfiAhWlEYakPSOcJDNNdMkgAcomGfGEIRQpCBbOMCOqgSlLopVlKHdeTVAQfaDCfpqakSkSdAZJiohmNoOYeWNFhZFlYcGnAilaTEDOVidbUbHDVVCDEbDAWlFNMQoZVaALkgnZXhGSDLnKSjNMIPZoUkNElETMWqOmLbEYoWSoPnYHDYjBRdkAljSiqZgkoCciYaPDiPnTZnoXRFoCZXEffPdKdmgmOmgPebjTeoLKLETgnBQNHMkgNeicSqDHAHOSERAoBcmQLqMXKZZbNVfLclDJShBQbUIAaHlkWjLkgRQlIEYPOTKpQERSZVSeRComKkJYVYLhWeUgIoNhEgHDdSUUpXARfEMYjMnMLChKFTbhIJSNoXaJKFoiUQCmiEPlnOJXhZPpDpMlgWkYQIpfXgiXOCf"]

def triple_2_4_20_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 43
    (checked_triple 2 4 20 43 triple_2_4_20_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 47 240 240 [
    "DOnnIpGjPqicOmQZgGQGCoFmJreGJIWHtVmRgjNInLiLVFmgkVSkApRDMtfBcOQEjubdegEISWRXrggNOtQZQiGGiclCEFGjSbDqpFHqenkpiYcdUKdiReahHRIshNMZmQVmaToeKAtkKWXmAjOjrtuKrjsZuDhNiYIaYJmcgEYCmuTDcOceLTTUUdQOgdiVbKEjGiriWCJJTrUEqLLDnDFiSYPQUekRaOnVOaNeRRQeTQCQqTQQfMjYRKamTSPsejPjrOlSdIijdfDhEFSNeYVfEQLKUOpfJZQEmBrjkbPVeAqcjSOMtttDGPVuCKufCYEBDLjQpMGRuTOemRtNqWtUefuUpYWACWsBFlLCCaqJdQBhmUodGKupbeniqVauNOkpNBNaCjDkhMuOZcmFIBLXaJuCUbTJERBBmsDHQXfOtjrrbMOkQuEukuTTOCltaSSWEWVemjQnlgdPioENoiRgPPngOnun"]

def triple_2_4_20_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 47
    (checked_triple 2 4 20 47 triple_2_4_20_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_53Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 53 240 240 [
    "kacqvEvsXYpCxwWmxZZeVBRmeCHNbiyMPssNDxUQrRPkoMOomeRJAbOaRiHIyAqBLTchvklnEkSsZDTUl0IUCpBwSvio0ZzEAAhpPYsRGcHFtpAstzSuSHBktZMBegLQINzFYdcVrGpzlRifRlooLhBGquCIkTrpwaHPOyMBIIHAoXGsrWMNlenLulmyJUfDsVOzACdVqqynQZ0abeANuzVwiLpnOWzIhxHRRalpuyHPNEAMjByWMtMSHFYxIKJeIDDuLzTeuxnb0mGdXSSbvINVjVRZyNxJsDObQTrIjstXcxHFRHWpKEshHbXbFkCoKJziwcljFRpHzF0jnhYHQuqliDeeQdLilFTFPAXxMNPsupmAzNMaKvPlAYAMemtsDORXmVqstsP0FAIxnOCbVUuGXaXNaNSanAjGWHFdKEptnQwNYNAQNDMcggcHtOboNmAUeBQdkVGHuqBxKCXSSoIGecXTUzAv"]

def triple_2_4_20_53 (d : ℕ) (hd : 53 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 53
    (checked_triple 2 4 20 53 triple_2_4_20_53Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_59Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 59 240 240 [
    "2KAzm0aoSQ62mbVO3BKE3CH4m1rOkolTw4CIEOvbfpAcrzkNwjIzyVqyqYAvaZWiCHLidRm6MQ2woyCjBMmXJGslPlyhMq22IU3afctFlvnrkR5v2tTDLRWxJx0KnblEWKpAk4ADoSyU6OhpAPqHT1PdXkDD6SyVUN2lFSFetOQtMOmhZAyIPTFzr2J1HurhH0rs033ffxEeKmvb2VpXauKherByiqNzGClRl4maLadT2iZTLnAQqOHmXbCKqFRfI5nzI3tGqMgfumsVWG3rzfYFR3Aj5sByJrvkrbJVyHTIXBuDVKq1iqMsCQCgdr36mXfYQs4NLP1MdbIZDT1LXVNpoAdmcGMGPf6jnUhgQRKqm6IMOpYXSYvo4rjZIVdbbL5cVvfDKffZDZ3VKZESMWWwCOheUnyuvrju4Do3OiDUEhunlAl4ckbhOF5s2oGQgTJSuk2NsIdiqmXE46LVLfouYuPUgqRU"]

def triple_2_4_20_59 (d : ℕ) (hd : 59 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 59
    (checked_triple 2 4 20 59 triple_2_4_20_59Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_20_61Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 20] 61 240 240 [
    "irokXCkeSLq8xzVfrVl2fyEACOFxZzXhoaESYEQPxyC0QUROhz5g87M0ltqvMfQTM3i74UPp3hD6ktZvGL3ZYFLNskuZbql4PKZFdrRgdfxurx0gUwGGmTrYjcd83dxA81MbFI4Z8d42ZBfW7TU5dhQUUjKofi3BKLnbMYXG6o1YAMhA1HutdQat3P7OPgYb7vEIH3lay1zuE5Z0H4wFZVG3A0QOEaFQTvR4cwFyQOkt7zzi3kqyP5yBZnmCYUT8kTwO8W1A5hzYLUP4qJ1ZN1dfKhT57NFjtlXBysOQ7JM4jrNXdRi0gAAeaHgHrlUc3zRXG7iDJvCuWXjtp88ftHq5zqW0Di5he7bMheF2rhFgd7EwLdbStgff0wlAmMEZ6AXo3WIMG8Fy6szVVa7sx43knk02ZPU3ES2WUS1YWJSxzg2GRVipZ2CVkEFm7CSjbhlcSU6DAj127wc1VHWhvlck12rIBFFs"]

def triple_2_4_20_61 (d : ℕ) (hd : 61 ∣ d) : Entry 2 4 :=
  sieveEntry 20 d 61
    (checked_triple 2 4 20 61 triple_2_4_20_61Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 11 243 243 [
    "EAAAAAAAAAAAAAQBAAAAAAAAAAAAAUAAAAAAAAAAAAAADAAAAAAAAAAAAAwBAAAAAAAAAAAAAgAAAAAAAAAAAAAAEAAAAAAAAAAAAAgBAAAAAAAAAAAAAkAAAAAAAAAAAAAAAAAAAAAAAAAAAAgCAAAAAAAAAAAAAcEAAAAAAAAAAAAAQAAAAAAAAAAAAAAcAAAAAAAAAAAAAAHAAAAAAAAAAAAAgCAAAAAAAAAAAAAYAAAAAAAAAAAAAABAAAAAAAAAAAAAQBAAAAAAAAAAAAAAAAAAAAAAAAAAAAHAAAAAAAAAAAAAgBAAAAAAAAAAAAAI"]

def triple_2_4_22_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 11
    (checked_triple 2 4 22 11 triple_2_4_22_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 13 264 264 [
    "3YDbVkplEcKX4mXt2WHiEx4SneIZkl6G7kMgVtDkcRTqlm2KoFhFkesB2wjk1e1BoqCk2F8Z1hIQXyBS7xMTmqIoYQSolNnk4yZyociObeIKzGGbJLHEDJ2KBo3erZ0UEJxuXFoGJQqARNDjWCIGYa6WLbjQSFgqGgTCXNZIpqAcjZgYwFnEziYgFwmMKh8QBNsqVJKVsxaFVYnxYG7AlF3eWyySZopeEiYVwwga3ZTEJMyoykBlLWQp1MDQzR5m3qGkEp7VBniFwsLR0Q5KJSKPDFbeBOIfkswtEtkJmSCLHwyl8mzF7JpsVyKqDVsKjISapoYQxpFvMZAiKklADVixCiAMlqAr"]

def triple_2_4_22_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 13
    (checked_triple 2 4 22 13 triple_2_4_22_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 29 264 264 [
    "vcYB4SiRedIW78abDASNl1zOeSOE/c4iNNbGb2Qd8mdOJQBluOOW+wCy0g/y8SLSb6IzgA7siZScpZ0uCi0JWhZphBimAqijN+Gzyh2CArrzph7ahLQNAyJVr6SEuKERvVppVnTtyTebjzjwoQ6guEWWqN0v8+1ILSVEjNiqkZCgIDFM8waau1LZqYT+UYrS8M0c3I4aS4Q2MJAOfsYuiEWmD0BxA0+AE2a0yCty4xHkIQLjzD3d5WhWxDqpbRHRnh4eiDgkP19j3g8FkWqA4AqPzokzuEtbPZvDWkxR1WxYgRkvmRX7mREk5FMpZhoJsXoMRSH0Gjbr6ZovloUH83Spi1wKTcDsTnWZYLCBVrV7yIlljAPK8gr4EhcYMukhtLISuu3sBD3kqDMep7toJRtYxuJmZ1gPbzZR0aji0KQUskxHe7S6V1Wj"]

def triple_2_4_22_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 29
    (checked_triple 2 4 22 29 triple_2_4_22_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 31 264 264 [
    "BegDIue0afgdA3MV4IUYlEgppWRzDSrTpNxphopdo9jCS9Jovui5JxtW6ws5rFaIRP5A6hHCFbLBPRwijcDY9mIa/oJ7Q1aPQlf3ehUzOA7QcMmeDY4jEOiQO3ETUp1qjsz5oUH6S1Yj6ip7OFkQgJcVq9Q3RZ+ULKqd5CF5N795toQeh1J0gCGjVJHbkGQTCOlxDfObe1zUttS6MzyXf8685T2keT3AuDCXKDAU3VmUfuXP1G4osydRAapYtgdt8Naev7xnlJNgWaGgeld9SxhodLNWmha1Ybj8MnsFyFCrdxRKJlK+65zD1cZEcRyW8dy5jJ4l8Il85W4yTvraNSeaEhBLZAbvjkPIbX08bu7ZmRvrvRDiTiFNfAnFn0zO2uw0PNq290WOBxuNPQwM1Lc2tcX+6asHW0YSQNiXop2iZGWUwhCRDyms"]

def triple_2_4_22_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 31
    (checked_triple 2 4 22 31 triple_2_4_22_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 37 264 264 [
    "kkCFfUUISaFQfUVBSfPfgidKaKVjPWKaTiDSHOEMUXhfHXgEUSDdRJfgaNGLEaZUPKJWRjiWLFkKXNQKAZLGkMUDLfQFgKkJZiFackFLicHMceQKJfBMbXOVhYbIgMXUYEKZPBOSNOYBTgJNHFHAibbFCHPHAAbSifaFLQkcKVLFNHhJTfdIWhCiZVTbfGfUKLOhBWGNikkkckWRPAUCXdaKeSMRTVZgQKEZHKBBWFSEiejIiCGVPCafKJFBadPHOKbJccIODChbMiiVBWbFMigjBMHMKGQRWRgEHeRWkGfBXJdNicIMbgCJVgZVFadUJFPLfJBVbdObKBhBdNkYaXeTfbdPRkRSagLakdDYAGchIVPCAIHJFZiQNFkiNRcaPhdYJSNNQieRjdUWdbQJAZdZJYHaYVREPPfcVKIeOkSbNVjgiXcdjekFSFLWLSKLNSKGZCVfdGcKPcDhjVINhcfLAdFGVOOENTCYJIGVdgjGPgSSaQcjUWBhUkiILkYDgOQSYELPegFOXXhe"]

def triple_2_4_22_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 37
    (checked_triple 2 4 22 37 triple_2_4_22_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 41 264 264 [
    "THfLFgiReNdUMDcfYMfLVHNVlnLWWHjaXaOWfkZMCbGkKBGAbbLBVMkAoZOeHPlIDhAWXfFUlUbhUgigIWJRVLVHLgWIODfdcfSAKiKeEghLNIkRklfAJLRUaGKFXRcjFKERckfiNnQGikjAQnXPhcCHMmPRTPhLYiNaQSGHhkbAhLEFPcbRDdAeLfommbcVViWQMAYkNZZOQQMmYoFKHBUbaioeTgRnQDmgSBZJCfIVFKdHknRllgTTGEhddQjNFSSaiYbUEbUTfSOHWPYBRjaUiRUTobPoIETmmbMekeNmUKgRlcdKbLcmIXGMCGRCkUYVNEHWhdekLcckCOLjgloMQbUEEbGTOMgQnWRYXXKSBDJRgJEdmOLCfLdNNXaTdgLnAAgiObEiSYlLkhdNmSNEghYhRUJNWOnITcYWVhCGcIDLXAVOjQXRRjAeRSCEhGFfYmjfPiSoenFTKobMnlbKRlMIWmIhVHHFLZMBhTWZgUIQoFlKSkGRXBMCCZLLmnEGGhDOSggcYdHf"]

def triple_2_4_22_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 41
    (checked_triple 2 4 22 41 triple_2_4_22_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_43Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 43 264 264 [
    "jbgXKiOlOoXDpaCdqCDgmGIagFeJTdJIaGZmCKkqJDcnGAJaLlbfDZUgkEBqHBihigUFmBKmWbIOTIHAJlbloPOIaSofYFEkhXHZRTCWOMpHYaqRGcEBefmClkbqYMAeFEbaiAHjcgagFOZpLKJJghlOTKIagGhjGpgbjLBFbMGjoVWqiqlnPLhNScqDeLODRogdHcAfYMUEmQpjSGTkHSPSjUVNbAMQGIZYpKWkfPUkRdhETDGkPCOHpOqnckkDmdhjFXkfRgWoXSPMPGolEincCnlWKfbiWhaZFcZbifkKnXOCZleIUVacYFTFYFoKWRhPhhGVmpOPLVgRJCiaeDPUVXBaIbZjYfhSSBbIEoBpaSZZEYaeOejbJFfCEdGeJFIanPVNlgdRUqSLUahdaCJXVHgXEjLWebWNckSkcgLpdehHYRYkoKeEjfDRaANQgnBNQfNNeJRLlgGqDnEFWGAAThFcNUEaJNEDIAljonJfBmgZGOhZNHFpMUoZOqkSBkWCdZZUYHFETKZG"]

def triple_2_4_22_43 (d : ℕ) (hd : 43 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 43
    (checked_triple 2 4 22 43 triple_2_4_22_43Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_22_47Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 22] 47 264 264 [
    "DAJPrjHepdoQXlZSOkYEfFeGNneFLEJZIBIgHHJmIfdqYemigbVnHKmeLTKLIrOCPiQIORVRkXVQTLuhqffinpniEfXsCWhNqdYgePtWRijoRMhMfLRUPHeiCqJYYAGCsROGrVPUQkWMBLVmnSjqoMFHCBSAHUCNnPDmNdMlEBFDrEkbkaNZBGPJQjAflnchSfACWNEiUjFLpEdWNeZWcocMhDkFLDtagEjqakYEUerNjZNPGLApDLaOBaPhViRDPoNfssJtqAdRIYhiMkOPBUsLTWunglijVQilZndsftfehhdSfgkKiidNupYlKFuRbCVAWFRbiGkHOtaoZgQJYVRpKEhOZLchcoNihHncFQNhVgNeRUgVEJZPumNsYlVQoZuiLhCtMIOMPmATIWItSECGadeliRlEfFKUFsNXfVcdtcduiZqDDSggLWQrPIeDSqYMZidUahNOqctYoRAgEYYWmTcnBUuZETmTSWBiftGaidjtlgCRGLRQsSADWSioXiQHNePWQbRIZZTB"]

def triple_2_4_22_47 (d : ℕ) (hd : 47 ∣ d) : Entry 2 4 :=
  sieveEntry 22 d 47
    (checked_triple 2 4 22 47 triple_2_4_22_47Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 7 288 288 [
    "NcARjzmttzktOrZuOWhWFejlQdSdhQGjNRJDZgI1rMkoaqRQOehzpbIMZrTxuqOoFuk0jRVRwisjscq1JyARTkqQE1dkMkyDeQMAZDWiJzuY2msuwSzbLATigbuUOWLsZBFoYMKBeYTtCglYtOAdxRykkR2kqhNiqa1aEKx0xabAgCuC1AbKiCDZFjicriINMKmmcSLIzuwmAkaA1daSJYi2awxiSQwhauTFjzdIZSMxcGGC2rm0aRAb0jKAExQNGW1AcgYOoSM1c0aNTDBIQdeDUQyJGopQ"]

def triple_2_4_24_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 7
    (checked_triple 2 4 24 7 triple_2_4_24_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 11 288 288 [
    "KQKVQhVYqUnUyFKIXYiVlgDhqJTUFe4IhOKZ4lmQ3gqdKQ1J4NQMaEqqkgSVkJzh6BIKJd6pmYFIUBEQBaXhImQp1AEkylHNHoDkqqDOIKakCEVgQqjYnM0MIa1cAcDEwllJCNBahqJGWJxZIZQKhSJRKmikWQpoIOoADFXcCB1JnZlI2ghQGU5JZMFYAYGcDMyEQYRqyF4FHmCcYqnGxZ1YieVGhhWdiAWGmWxEBinoVpFqANzdUoBOXlmOoQ3REpQlqRSU3IGIRgnI0JZeBkoNGkkUBaTdhGmoHhCoTSVkYmGJJWhVjKKETc4RnSBkjQgICUBSna2cUWKpSUxMgNaBESkeYRnK3RnCUWSJaCjoCijqIdlmIMhoRRDgAgII"]

def triple_2_4_24_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 11
    (checked_triple 2 4 24 11 triple_2_4_24_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_13Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 13 288 288 [
    "merVqW6OHSCsDcCHxVleTBSqwVWGTdyWFOrNruxaBjkgLqbJFfpgGHmu3I2lsxHA4OJIax3mEscpZxlixYBNSarpglUUKSxo3mCxpVnIGUzhMwjFiFoqISrGncyeLxaOFSLjKbRskoDumOBTHQJxMXVMgF0KAOwyqJcuUeqK3pYGQCkoasrg2isugS6cggXhixUMmNGdsWJQHwpsLPjx3AJaAPBu3wJNVW8ATpKLZeaWlS5VMUBiCuWOcJTs0whUEczJbE3gktMbzxxWaZaA0ZKrqVnaYW7QkQot7mFw0YSiyUncSCVyCkyksxkF8JGLQBMrDTzMlVQJKVaiQkAIQxzMwpIZwCnJoynErMIyzgpYgALjoFBnakHGAuYNAnDl"]

def triple_2_4_24_13 (d : ℕ) (hd : 13 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 13
    (checked_triple 2 4 24 13 triple_2_4_24_13Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 29 288 288 [
    "kW1hhszjFM22soPEUUEsW0czePOqQaEKeezrjEYJNJIw4EdwJPjSYZjP1RLuPkRGylQ9OrtnQe1CgAu48BHqQPayWbPY+SIOo2xMwsZFww8pkCjFdj4hSkoqYrCwnmxjz21tcIAzYFSmDsSYjUD28SPAkADLYmoHR7TwezptwsmGFSEZFPbh0gqtqcV+GLbV9tWsNJcpNeT/uSaRLFx3WpOXmqRbGwAzRogIi2RTCjgrkQ5C2BMo0lHvsjuBdae1GOvduGlU4cRbWHVpiyQnnF4qQ+AkziTeJp2cCqzMTZXXbFPgMRRrSsQDksB82biOXVKvekG29goQNiN2yVtr0H7eAuC2BMk1hbxqTLub3wRDq0zD4OntDW3CO/GBri5kQMVeitHTMLHwnYeNcNvWHUxNxoubUgM5T+lKZ3egY3Mh6UyQTEzFFAHpoHCeG0JDS5mTAjXjLGNRaQL+yZH3kDGtKmrJFHbd"]

def triple_2_4_24_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 29
    (checked_triple 2 4 24 29 triple_2_4_24_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 31 288 288 [
    "jumDjgzewBY9sLUrGBDk9ASRQi0UHjlzphsx78qsxsPt1sMgdaX8miomW9INtMpE9rym3Lvw6mkjEBxavTkMhntYNj3AURZIrJwxSXja1MN3oH0mLQz2H+SoPU3A7o4oX2s4REBZkQmKC0UrCV0Mv0tpoiJUeYmOC/GXfk8x4b36egazbEPFQPjoQGr4B50HZATJYvlBeXQeCP6pKjtkit6K0xVjyuB2SV7wO9gyz4dsEiubaiy45gIKbAOFmsXpy1B0k+bdf7GWx51Ys8kcIGukQqNbInHU3LtR2famHxpTNklxCBYW3fsATLiPMf1VKPti2klXeZ8upnqMIY0opcoXu7Nh67OklbuiJs/4sn82goS5NSsXWOK4tVfsO1Bsj1pSSRkSu6uG29mg7ar3LU0UO0RHTfOQmTshKHwhKylwvg1Wjaz3Qq7bQ8zyeoKrYPplOrC6NDXO2A/mWFqjaggGiDx51uKS"]

def triple_2_4_24_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 31
    (checked_triple 2 4 24 31 triple_2_4_24_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 37 288 288 [
    "OTgSQFZdVPDLWTcOGBQEQhJAYfHaeBhJBhLWVkWbSNJRDMeXNhUDhJTNdbPNaYdRPHNXeJjkOUVNXiBEMTTSaCKUVVLDDBIMBeidihNRNdFEVHTAbZGTkjRUIKETPYUHIGcLMCAdCSSSbLTLXdfbkVCIWAeWAKkEfHkIBGFYFkjTYJVEPKheUIfUSTVCAPaUETBTibhBINfEQJaXZQYZfZBGDFCcKSNGXCVEgFcXTVKPJZNkCSaWPMNXQBPhDjZfADPhgQbhPVMiETDiGEJBRNDRbAOiGgPHKkKBFbYQgHfPekSJZjFdFITAaMXWOjITjIPegCeUBLTDfNOcdGRhSkKGGigEIYPVUTVMYjFCYVESTCOeJPdYMADAfFZMFPEPMBMYHfVLeVbDCMORkdDfeEXfPYWLFZThKIOdHbUkEZjVOZBBZjHYVMTBJjZgYfPXFQjTWgJFWZZQikJQScKdMSDggijhTZHURbRNiYfJMNSfgMMBGgDCjWIegALUkKPfNDRkBdaYkIJIUBbakcYaLfMHdSLCRBGDARLCVdFCLIfUjJRUijOSKMRKFAeUiVLP"]

def triple_2_4_24_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 37
    (checked_triple 2 4 24 37 triple_2_4_24_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_24_41Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 24] 41 288 288 [
    "aiMViBFBakToEJkkTbjaVXnfDSYBhFeMCabYSgfjOUlREcIlUNafTUTKHVhBYfMWbfmFeTORJjIeHYkBnBNYNUnbJdnYGVeDgnmQeGlTIEiCBcKoYKQKVMjAnTabMGfGbCjlmYaMkIhJmIalecMoRgFYSAhhZgEiVBfjDlijLlHDPXXKWZUgkdZYNECDleFmnKeWiWaImPfClUPeelQWhKViQfmRYTFXLKZFhOUTKGJWjeBVgQEFeRGECBZJNnHOARCLTjSMFkGOAPQfiHEOKDNSSJUSFmBIfORoOnfneKDChXKKDcMeokEUjFinQfWRleciFSUMNBIHhaZIUCXSfmYRFTWCSZlRijeJUiVGLWLSSONglReUZlDLoeTkRbilCXLnFEmOdTYQKfNkBJDeiVCoglSaSWMcocTkOmXVaJjTIcFkSjOohnVjDBKNoJeTLiOZPnnADoHcQLiZaKlhGRMYmRXHgUhThYbUCdoHYOeIPdUoaTjAXeckmAcadaioICMgOlDdNGkHIXVSZhnSaMmnoUIQOBRiAMoPLDgjSXmiANhFYRnikTOggQfgSWUl"]

def triple_2_4_24_41 (d : ℕ) (hd : 41 ∣ d) : Entry 2 4 :=
  sieveEntry 24 d 41
    (checked_triple 2 4 24 41 triple_2_4_24_41Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 7 299 299 [
    "zF0swRDNqgQrwLyURABGIFkEhYUKYmEaBbSsLWm2EKzcsJtgpqNpVkWmyBFZcoBTBalTaVg0WJVdqukyqIDDzFGw2JlgVygK1z0UQCxgiZtpokNIhZAAGCZbF2mIedFzqYOgprTED0wehrulhpJVaViwyEqLgdEGLEKdyrDoQAlw2oWFLqSTuxDaxbWgKm2MSZsBxMhNFaVmTDxNUGKd2esJyboWep0pyLuxbJyreEcEOojJAkEtWoIct1TKGzRLleOobDcxLEtNeWtVQWKKQ0BiDdRRuQoEkaVhJddZL2K"]

def triple_2_4_25_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 7
    (checked_triple 2 4 25 7 triple_2_4_25_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 11 300 300 [
    "QlIhzQgAHSxRiqUOXgHcDBHYEiyoXRQolAHNzkZmneYeZcDqQAqO2B6YpqGplUTZHNqgRkGM5F6kVYWVJBCqQmBOaW5JGCZMyZEBiZzRkeDkBFJGqe4IDUCNYJXEUKGACZqNGKipoCCkXYpSVaYV2V4BjMxJmlnMkIBenIGQ6M5MjYhNKW2BoOyMXdkqpBgUnEXmSaReRQ2YVNwBoNJOnIDVYaIg1AIojZXJYMQKxBKYgNjSgInSJBpiIW5oqoYREgAVAYjgTl3RkFXGIhKdVlFSIcRgKVVdGJkZHSiNCdpqFNhB5laCIk4Y4UXBxNjRyEJgmgDZ3AFJnF3Ipc6MoNUZ4RHIAZaWwMEUIOnZqhTCIgEkGRBRkiFS2NoAnRKRyIpZBCgOiWSEagVI"]

def triple_2_4_25_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 11
    (checked_triple 2 4 25 11 triple_2_4_25_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 17 300 300 [
    "BhAMQO2BIgIjY0CtgI9Ms1aBQMkSoSC2SIeLEQggIW4FSOCwpMpjT0EuSBlcEBCBatmLpgrnbEcHGy5CKXRdaH1ilIJxjMSriglCIww8UQxL9aoxIEAPRDYMpUYVYh1L9aiTq5QGVKgAh3YcOsFz0Iim7xGG4LUcEl6YGqi5BPsEyAXpnLIWhRL4SHCs4UmRK0Og2Ilcs2LMgC1zZQiW4dMo3TNCNnA6CMRIpcmVZBDCVDOYlRRBBLyK1IwWDsCG1A0EhSbheoXDSKKGjBCqgr5gNFr1IsAoFEB1qdgrFLNKoDyAClhxhIADBdeIVKgWGxzVesAIdOJHUJOChjUOFyBgUGXDgUmFCIMmhQlagyztMsjCSYKiIMIFyLcANYCGIuxoVaF2BOaqHrsShVY4GuUBtAK2gJSChLBTgBbBCiVLxAKDMVMmjYANiwIRetgCmaQGAFaKiz5aQBKUctQgdQCFMpQLIiwUuhZkQQmIdWmjhlAj3gIe"]

def triple_2_4_25_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 17
    (checked_triple 2 4 25 17 triple_2_4_25_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_19Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 19 299 299 [
    "HgbsOyzD6MkELOEGAhRiHFzNIhYrcEmwAgKwFyYaOpIANiVysUoAQNCqkCVkRWr8WSiE8QAG0lYwIkBPjYY5iDDcAcORiIjwQMFChiC5UhlJBdy25IBBIJNSPCroSSWwViyYaAgQ3qteQ3rEQioCBfOhYFiKoU5WEIC5SulgVYpV74AxnqQgGnJ9Ux0aJCO445GGJCEFBk0EiqoSSCJJBJbEET2aEmgEckDjher2DxiRwoVEqgrVeKY5ZMAVDWEFkRdWBHp9OglbRKSnqtiEWq8OxGYkMwx5wUCT84SnSstIsRYYMs2gtOjxJGTuIqJUmgB5YDHiEkly4sSIYJWGIATaWrRjhEhCCCeBnzQanzQQMRUKMWmDkxSLDYEIApDAIQlTdAwVsJLvjzBOKABAjq3BeIoGBZEpAiFPmFAiaBUQQkwIwIaRGQNQgAQhAkgYBIpHDEBwgKmKq4TNivmaMiNZMximW7JIDxrFCA04IdJ24IcrjAC"]

def triple_2_4_25_19 (d : ℕ) (hd : 19 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 19
    (checked_triple 2 4 25 19 triple_2_4_25_19Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 29 300 300 [
    "ITkeJUiAaxIhqqKORzsAD3AdKPasVO8bad1LZVYGhHrRv0R6pV0bYlENdNkOi87hwIgYqqEwejC08LXVv4RrzILSkRosOhsPTJWMNRFMDTpii0Pq6EhriAWUQcOwuz0IMDYXptqKWTaJkFvilaQTAekb+QXYK2AN1nahx5IELTKweHbsq8pwG6BIxvDgXubeqdBRKcdwgblaUMtebC7H9WCgQKRx6bbdAZgYufjmNuqb68IeX9NfiAhDeauIWyqyaW7UtcCmmh8IeA3wt9mcJeMfC26wMHLMHvbuAhmtjktHxBmD41ncGpKEMEOu0dzthAibYNKUCuJO51am01ZMoi7AcaxzObbzyJYkCEJSG64ZkrCOpVY0hMer57BOVDKgdNA8KrbbFeuci4Ep0yL04Qo4IaZTWXxo2IIvhDXaSj2SUXqgEAjpwO8g3RFEoZ9FXcX+6o1ox1pdhzcwcAnSNjwBKtACAvEONk0kIhZZxPD4QsMAutuQ"]

def triple_2_4_25_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 29
    (checked_triple 2 4 25 29 triple_2_4_25_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 31 300 300 [
    "CTkHGuI1YWRCCooiyMD2uUUqPhVwjcczjRcPEhgzwRiRuTsoOEBmYYK1Mi+UotCEhRInwsvGBujz28Wta3kUaPScdw5j9CZJDY07lchQe0snY5VSXPFAqJP05WiFSmdDUjUmloQeCO2vS4zsdpB6ZSIM8su5qHa7Lv3sASiQ3gVGrPByjTHdYOCtUIatiIroelmijFawLukGF+on5o+3pu6WtKMAWB4IWP2kDoJVjg20nINUJX8oedDO1J8J30zDudOT87Dss7KmBQjGXri9UX8GmZ4cHh396Y+cxF5UhwdGlcNJrr8RIJPcUbpRhQNsgFxoWo1h2eNX7WHyhiC3OM+55kw177cBZ1PH1LqVYB7J2vILe0QKPUNPc0jXcf1S69ZLLr7sTPMuaTrXFwcKOz0EiNwV6uPAADs6nICz1h2W21Tc/kPPZJXQ3l2Aqh6VYEbcoUKJorjrQEroCUp+5AUPg5VosJCqLdqvFVkf50L8hpRB+cF6"]

def triple_2_4_25_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 31
    (checked_triple 2 4 25 31 triple_2_4_25_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_25_37Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 25] 37 299 299 [
    "JAjJQMScLAZjjHXbVkFZfkSXEANciKLQHTEDOKiUJPBJMBFcFNaMZAVLkcaQjSMeJEYPkBIRNCECiTeHLNNKOPUSIAEHYNZPcVfBWcckcfHEXKQIJAZYQHbFSMkFSVHVGjeHFZDDkchUBNSBkZNdfXgIijaHZYfPFKQHjDTUgFPXHYNFEHHbRNFVPkbgGDaOkOIPINGKFGDcHbTSQUQDLYfFfjMXUNEXBTgAZhOQIXEQLKcdFEHjZJIKeFSGebggZENOPeNaFkAXUDiLJkFKfijjLgQdDYPAMJfACPJQRGKUAETFNBSPAYEEXcUgCbYMCBcdALSGRPFXkdfJRGiTHjTNjbSbLXNgBFEERPFPJVXBgQLTJIHNPNhcjaUIVUPegPjhfeATMaAFbXkVAiijdLRSObaATHAdUhNaJNAMdcNQAZEeZYDhbELPJGidaGjZLHePHFeRdNOejagjeZYAVFPGOAWhZIRjZILESLNcjgAZUAhWTdTcgUChTEgFEHKaOIPDYOKYXHGXTPiEAEYMkBQcgjNKjRQPeNBgQciWFVVGjMeLWMYQTAHbRUNOTQgDUBBNVdERZLAfODAkLOdKig"]

def triple_2_4_25_37 (d : ℕ) (hd : 37 ∣ d) : Entry 2 4 :=
  sieveEntry 25 d 37
    (checked_triple 2 4 25 37 triple_2_4_25_37Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_26_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 26] 7 312 312 [
    "Rq0cWwquxglTdtdqiqFAAmZckUkarows2VBxN1eNddOCWubQegyuEKTeFYVYrNsWeEskd0xODdEKVodTVCVLtE1WLGlDMzycxZYgwAZqVTiIbpiqMjMITKikJSxGqIYBbb1momLGmFILclOQmkxkbkaRMxboejWOaQjiVw0ZMkMjzjEAAyNO2eqSO1MOZhhFdOb1dTZKbiJMAiqh2OEMKEzFFxpqkiMLODI0cFilZKUZCpZJTAuTldFQsNTgEbwTixDANEpOdKVMl1yFBuVSUbGhhpc0tChsIsaEsBYaVpcwstjtStWzdjSI"]

def triple_2_4_26_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 4 :=
  sieveEntry 26 d 7
    (checked_triple 2 4 26 7 triple_2_4_26_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_26_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 26] 29 312 312 [
    "CHEQeINZZiPl+M3KB5gqbq8tUOJgpuAp5atXgrBF18qF3ocmulLD0BpOjMM4ZMU42mTQUkKVbOgpwSStXiwNB0rsRHi4sp2NOppXkBRLXRl6wmYVNvpAqbGlbEgTQOZghKA7owrFGAgiBDp0egCkE1RIpWpBsFibUtjyISyimlLtBWDiXYwGDG4EXtY2JBjhh6AvEodB6yQ6EpAr6QbUUKxupUERyLUfFBRo9CKC1gKzH1MyliS3oWCtMeVTE0exZyOM6gGU5NT9Ex8k5RJpc91gEplfSBLokYAbk5cMQYozQ0ZANHUFGKUhgiPNJxwu11lnWjGzVRpZ9dZQrp2c0VyaGbOzyNMJJD2J6Tr4HuAnAFoQI4DMEhJsZbYcJtbt20jWcnb10xjrTITVWoUFbV4WjHRSLak4ED4WT97QGc4oyto6WtZZks8oncods3DTvMVJs0MKTp10ghB3INwTpyu1VBU5Flby0RFO4OuDdc49UnZlzU3EMGGimy9k1OEtBgOmiS20"]

def triple_2_4_26_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 26 d 29
    (checked_triple 2 4 26 29 triple_2_4_26_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_26_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 26] 31 312 312 [
    "iIFPAB6o/kpCgMj40RcvOt9EoiUFaxqtW2EjtLpbsrZdyIgBxdjI9k7uu3CdB5SlDvRLBtIwSdyd/pXVcDcKfCSAbsiinfnM9JGEG2DUzmeBTzjWDgBi4ajj44pYqOpNPeWshfstHZf3USCy5ckFhgnyUGDGRPUTC48KBIb2qJxAZTRtt5+0n2zkIKKwE9gSWXRNUhyF7demOS92Pw3GpxpUPuRbGfZzm34x6H9C37npIhWsc9rrR+bh4THYvHuE6Ahqcu1lBdbmE0tK4i5uWcDhDlM2t7G1LdLkSX2Z0opKH4MlMc+5JgtC+cej5kt7BpiJlGeQbb4uDh447ej2Wj2jFIiziUDLlekAa0RZ6LbuRu4Dn8D6WBzqpMswiAsXNpNSjJIC6GfUwW67xt9Vig3ryPr1zgknrfijv8Z3UXj8Yqlpoym46BPWYOwJpZcXQe+AjkgOpCG4cloDh1dKwilgoT7dzMVTcYTkNkDjCdhWECNrTv2oRJKI3QSrDXsbI8I9qbvL"]

def triple_2_4_26_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 26 d 31
    (checked_triple 2 4 26 31 triple_2_4_26_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_27_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 27] 11 324 324 [
    "XYwAFOmF3AhR0Z6ZmBmSYGaQYOHQ3QKSkNYN1Q2oVa2hIOSkZiKpmJIMxIzdlMVByZCUzVoqmGlShq3QSRhVIGUaVaUq1R0k5AxhEqqqyMJFFKzZyFXaIVjcTBiaaSEJIlqOHBDMpIDOmZpGlRpKqFQMqNpeDZnIDZTFhkYEmUCklNmKoCRN1NGmpODggWScZQSoIlWpihHeDeWQ2EBZVaEQZqQBhVqmYBpODqCqqCqMGlSOGVIMYNiNjWWUWEKJTloJQVzpaSGCIeEBqMJNCRWYxVgKjdXAhp4JgdUZFJiCqNgm1dIIlaxkqdxVZiwJVOJoxhBOJIUAJgQcRFJAjFFMzd4cjBwBEOpOBCJQppaJUgTF2lzliGEkhYKSXljEwpVUJUpWBZ5gjQ4FhREcgNaJRlaZXG4YKeyJ0JYlIVViTgJk"]

def triple_2_4_27_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 27 d 11
    (checked_triple 2 4 27 11 triple_2_4_27_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_27_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 27] 17 324 324 [
    "pRwwWnxrFMoHTAZqnAwYABYYANn5sevHDABqwrtMhxSwcLyC6EMG6saiCkgME1qIQKQy8AHkJMUPCsJGtAUYEi1zceh1xROvERJYuhI1AkXD1emCokCJnzxUBWQgSDB0EOJGyhCnUD4UmX5oCPxzEWJ2qEUJYzIIoHwQAIErBYAz4tSPTiYClBYRWmFo1CP3ACOkhhhghyiscwGysgFgxFQLhIkYjADWKGgBaSCYZ0ehBJ1ehFwsMKFA4SBRoscFjJMKCoQkCLowAXg1roYjFB9KBiqJUOSDoUgGYVAITZwIEiCIAuHBxKvFrpMKHilGwXSgCvXJUQjC5AJuEU5Ai2jEKMQBBWilidUQkyQcmjK5KuD6kgCVqgAEBAcQnw4NAnQToKvkaEEMiotgmGcgKOTYcUsT45SLkIQSv2KEcnFI4WCmg4CHnxVKE47AJQIpoUoAClUFSp8Mi2K0GwgDceB44BEKiT4MLzYtClXQ1YhT7VAOgL5Iwk5ICozjICoBwNcMGAoIIIyMUGnDdMwEESQjE0lG"]

def triple_2_4_27_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 4 :=
  sieveEntry 27 d 17
    (checked_triple 2 4 27 17 triple_2_4_27_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_27_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 27] 29 324 324 [
    "cczBaWxkkVuG1xsrRjFEEW4EYv7ApMHwVyNl1G0Es1wWLwVkrCQchzAO7mgy3k9Ie6iMImqRQiGhlTKck6A8URY1CspblDDy02sdsWWHEEkp0KSh2QgUY5ZxhLBNasI2wxM0IDw8JNp1SsOnZlBYvp4zSnO0BdzSFya8YA9KISsHV8GJ1iAybuzsmOZCQYibUWCCLzyMiRWL4EG70gwWiUp47x2Mgw4akRWwBwoMmdFwYawTqRkNfLF6uIo48Y1JVLeRiliPFXMD8YD1IAGuMtiShhMUcn7osz1y+tLc2tliPAzKizDBMylz1BnhdgkIZR4VlD66ePaONXpTgkXDH5bK48TGBMhgAMoCFRJXV16NA4AcFU4zcR5q8eLGC3DZhiJUto1W5tI7Cc/QiBaEGPOQKwonUWR0nluFbXCarOgBv1wNEBUcIc34T4GdbHnBCSEtmPAIVhVzP67uup6K0YqrSpmmVTGkB59t3TXNu53UewGmrzCiZR8O4Vjq9U4m5WOJcek2ZTZJhKMyMy8E+V4j4Fcu"]

def triple_2_4_27_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 27 d 29
    (checked_triple 2 4 27 29 triple_2_4_27_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_27_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 27] 31 324 324 [
    "4UIuiiLXR5gBttAvkhBUVdLkZ1ZNUHxzBNmw8DUfwDuWOgSc6jAxtjQpbfNc0hDtj8ZRTDPCot1rRyVhP7FRPzinCkLIks2Ym/cf3VIcvPmGT2JtAHIJdfExFDN+kVlUOp8Y+GngzxZ70NGm0EpmsWusWQ2mVIM05Bw7gPBmxnsJZh9ha/VcYPQoQyD24K5wzOoO3om9jHMnuH+eAnkGhDbkTM7DxpkMKeOkbTDfevtUC1u17xwNI5OE1CNCjnSW1MtsyFIrfVSPzQvWnn4boZZNgstkAh28AWUVpzOUMtTz8Y8lxeWAQD+ojWjcIWStXOXz3NScyGYqqjmvGw8YqUKE7DOUgg+l8NwaPzMrGaiXnWr1mQ4IuXCIodis8aecLbijyFjxDe8zbUd24TZ1BnlKeTByusuqj2eK9UIn4G1skIgW1zVCXPqaE5Bgcdqkng1u+OXtRDTJ3Jfpg0dcaoIDahL5qbFe0ZUPAw7hv8cF9qrw4NSXO4QIo1elKkCnD76jwdnepeOuWUtZpoWFYIRleYk3"]

def triple_2_4_27_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 27 d 31
    (checked_triple 2 4 27 31 triple_2_4_27_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_28_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 28] 11 336 336 [
    "gkjIIITVqYlQTmRFXeydWgaI5UhBJkmJgcBcjl0BahAESIIBqMFYSdYQ3gEOzhXFXAxNRSVa4BihahmADNJWiJwQ6YwBklCUnEoIHKHohBGNyUgWyZTq0R1gXUWCIBpp6cKIGYlGjkGgUUjJBEhSCqmdlEiMSh0BDRnNTKUAGRqgkdGO6hgpXCYG4BCI6QBUAS0ARUmKRajExdIRZJAkBAGEiZTmIRidxR1dGcVEypxNFRZkIhHiaaSeUFpCEQqewhJglSWpFdwgJAZIlQJaJKzYiS6lBM3UWiZN3NjqVYVK5E0oHKaMUiCpzdRmaUhZoOJZqFxMleIOAkoOkq1FCVCoCI5VWqkIgakgkAgagBiYBNihWVSFJoHCyMpGzp5EJhUKKFqdkJKGAKGSGehGIlVmAZGoGlFMwlJBVNopVgkWlIXmxoAEFAIUKiUEXmKK"]

def triple_2_4_28_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 4 :=
  sieveEntry 28 d 11
    (checked_triple 2 4 28 11 triple_2_4_28_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_28_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 28] 31 336 336 [
    "UsVLYCkvrlYuam2vu/Yo4oKvzEalZuRE3lIpjEVlgNbkBglDShnC3uCvsEosXBWGGNLqAOOpo0eJSzPt0+tcD+HNEwygcF47rYnFrs9GUikqbJltZdawMJPeuRl9oLaPzTkrHsHUMc2UdI3QRa8725Dw2a68F7FR4WVMSgWLuW5owXlrqQdAto5dFFJP+8DC7EwyWcq0HbQEDy3BqxdXpnUGnsEyrFDjHw26l42tHdRAnnk63zyWaNDT4SnHlRCeanYm4uO3eXHEnNSRK1wpMdjrXnUtP7ngo0OzC3QBiIOtO+ihYXL9Mh8nZ0uto+R1A0JzAgEcvnJSP2MVxlJILGcI4MA7ZVz5a4eUsPUwx5Cb4LLFDl5RgM9igX6xrWwJWmMhrMEmKphLRy6yaWE0D3n0TWpifkPrAm8CqbnO2keD26Mpmt42J4mmuw78k9wcSgxklyT0zq2PaNM4oUQhnm9CUc0CAbiwYbH58LKEHRe+kSwXJhfi6xMbgB5NQXpeKS2AMsvCEmi2SJe2jXMUN3fwaozNzgckQE8dO4W/almrRVML"]

def triple_2_4_28_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 28 d 31
    (checked_triple 2 4 28 31 triple_2_4_28_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_29_29Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 29] 29 320 320 [
    "CAAAAAAAAAAAAAAAAAAAAAAA4AAAAAAAAAAAAAAAAAAAAAAAsBAAAAAAAAAAAAAAAAAAAAAAYCAAAAAAAAAAAAAAAAAAAAAAwDAAAAAAAAAAAAAAAAAAAAAAgHAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAAAAAAAAAAAAAAAA2AAAAAAAAAAAAAAAAAAAAAAA8AAAAAAAAAAAAAAAAAAAAAAAoCAAAAAAAAAAAAAAAAAAAAAAQFAAAAAAAAAAAAAAAAAAAAAAgpGAAAAAAAAAAAAAAAAAAAAAAABAAAAAAAAAAAAAAAAAAAAAAAZAAAAAAAAAAAAAAAAAAAAAAAwAAAAAAAAAAAAAAAAAAAAAAAcAAAAAAAAAAAAAAAAAAAAAAA4CAAAAAAAAAAAAAAAAAAAAAAwAAAAAAAAAAAAAAAAAAAAAAAgGAAAAAAAAAAAAAAAAAAAAAAAcAAAAAAAAAAAAAAAAAAAAAAAuAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAAAAAAAAAAAAAAAAoA"]

def triple_2_4_29_29 (d : ℕ) (hd : 29 ∣ d) : Entry 2 4 :=
  sieveEntry 29 d 29
    (checked_triple 2 4 29 29 triple_2_4_29_29Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_4_29_31Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 4, 29] 31 348 348 [
    "t7bdakTYnVW6F3E381OSp0IQ9B/+d9ZCvA7iEcQJx9acsrVFTH43GckLaBcGZu0mZpRdgY2BZRM8GOuGDP9k96EzmZdOsThPhfJuYSCOd6S/dbBrikgz0udZzsnoxW4eQhHqoH6xgrMyGtdB3GuMRhHtxDnMij3optbOIFQcL9SnAiyaIMPR6852A1Cq4ZRamKxjhSruHNmXscchrp9CdlppufxyTfoevOjL/gO2qExyC0LmmuuZs6e+6tZH3aR7RunBiaKOZVbcKyYfP7n+hPqXlHLcRYwVLTGYIFL3YHxWSL0V2QGUmbtWubFdBKAFsrp6J7mPbvcUKHlpE1F0w5SF6ljzaPtRR1AOPiqEmapNv2zLISmGNT4oAVYuxUAcZyej1wU+6JCD4EgTAf8CxV4Kxkps78Uaf8RFcrk7bAZXbSliatAjMO5lzDvW3avg+AyXc1nDtvnsn7W9Ua3i6QQfKybIo45DCl0A5oSesOrUDoWodiym62FwO+mJssIFiI6X41cSzyjPpuKEaDPlMxpywgApDckS3C3IMA+y6YyF6x4HTYYANQH8IVNU+R2TARaX"]

def triple_2_4_29_31 (d : ℕ) (hd : 31 ∣ d) : Entry 2 4 :=
  sieveEntry 29 d 31
    (checked_triple 2 4 29 31 triple_2_4_29_31Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_5Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 5 176 176 [
    "BAQAAEAYAABAAAADAgAADAIAAEAgAAAAAAABAQAAEAIAABAAAADAgAADAYAACAAAACAAAAEAAAAEAYAABAQAAAAIEAIAACAgAADAAAAEAQAAEAYAAAAYAACAAAADAAAAEAIAACAIAAAAQAAAAQAAEAYAAEAAAADAAAADAIAACAgAAAAQ"]

def triple_2_5_12_5 (d : ℕ) (hd : 5 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 5
    (checked_triple 2 5 12 5 triple_2_5_12_5Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_7Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 7 180 180 [
    "VTwCiOxrLChIUOlrQgSFDFamdt0uozmcAcpsgIBgJ0axlxrYG0mTS0SmRpjKJVFsMEZK2hCQsUTCxuBqByUSUmaE0adZQDzqVhpD1oeq0hYwGjpBQI2mMWuFWFF1ViBCIFD2pSbwVhcGAcRyTMjAuGKWCSi0JLzpkON1yGjMDODm121sWFlW"]

def triple_2_5_12_7 (d : ℕ) (hd : 7 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 7
    (checked_triple 2 5 12 7 triple_2_5_12_7Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_11Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 11 180 180 [
    "EIhZFMKSlS5dGi6IwplcwdlSENpQhNDkQeZkEdgeacidxBGZleEIUOEcZNKhpVEc0lmoph5IlWKCKCZQlEXMndwIgQzhnFIcRaHo0QjqaaVVQV6YSiXdEI3JEcpqBUiNhMEiqZSdAKxhAihM1YqamGKZYaTFQclNVBwAVgmKnMTWZqGpYogCUEAZzICGYB3hEJKUjmACWAKJYpSFogKIHKipVgCYJlkZWgzMwMGhacyIJoio"]

def triple_2_5_12_11 (d : ℕ) (hd : 11 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 11
    (checked_triple 2 5 12 11 triple_2_5_12_11Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd

private noncomputable def triple_2_5_12_17Data : Packed × Packed × Packed :=
  bezoutCofactors% [2, 5, 12] 17 180 180 [
    "IHcZcFiTgcMIyMOBxrJUvhaseAGagIkUo9CsFCqImhylAq1BKOq1i5CCTDqcj1Q9AkC7cgjRycYHnS4coGoEguj7QGHVRcSsAcYGiW6cgh3aZYL4jAJGQiJKQB7cAHxTtKFFoheCTBlgr2BGOQITJOCjgVMnkpFMKRosGvGB1cklbxIAVYFSD3ggaiEMhONoj1GFCBVMQwZNcIgo9GJhD5GAD5gOCEg0SFWoUKpRKAeCowEEGnQUeMFyhMrxhwYk2CQcEiLYWgh4pEJ4qUAFYgNMGGQ0CQnpRSDRJhKp0iBL"]

def triple_2_5_12_17 (d : ℕ) (hd : 17 ∣ d) : Entry 2 5 :=
  sieveEntry 12 d 17
    (checked_triple 2 5 12 17 triple_2_5_12_17Data
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hd


end D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourCertificate
