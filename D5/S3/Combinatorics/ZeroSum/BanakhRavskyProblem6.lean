/- GID: D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6
   generality: I
   mirror-B: D5/B/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.claim; result=D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.result; claim=D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6.claim
   digest: A decomposable integer set of size fifteen with minimum zero-sum size eleven. -/

import D5.S3.Combinatorics.ZeroSum.BanakhRavskyConstruction

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.ZeroSum.BanakhRavskyProblem6
open BanakhRavsky

/-- Banakh and Ravsky, Problem 6 (Aryabhata). -/
def claim : Prop :=
  ∀ D : Finset ℤ, Decomposable D → D.card = 15 → z D ≤ 7

theorem result : ¬ claim := by
  intro h
  obtain ⟨hDec, hCard, hMin⟩ := (construction (k := 8) (by decide)).1
  have bound := h (A 8) hDec hCard
  norm_num [hMin] at bound

end D5.S3.Combinatorics.ZeroSum.BanakhRavskyProblem6
