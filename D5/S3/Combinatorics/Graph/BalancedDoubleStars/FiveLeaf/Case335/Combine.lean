/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case335/Combine
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Combine the five exact restrictions of the degree partition (3, 3, 5). -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case335.Color00.Batch16
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case335.Color01.Batch2
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case335.Color02.Batch1
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case335.Color1.Batch5
import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case335.Color2.Batch1

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

open ColoringCertificates Sat

private theorem edge14Clause :
    [Literal.pos 39, Literal.pos 40, Literal.pos 41] ∈ case335.formula :=
  List.mem_of_getElem? (i := 52) rfl

private theorem edge17Clause :
    [Literal.pos 48, Literal.pos 49, Literal.pos 50] ∈ case335.formula :=
  List.mem_of_getElem? (i := 64) rfl

private theorem satUnit {v : Valuation} {i : Nat} (h : v i) :
    v.satisfies_fmla (Fmla.one [Literal.pos i]) :=
  satisfies_one (fun hn => hn h)

private theorem satOneRestriction {v : Valuation} (h : v.satisfies_fmla case335.formula)
    {i : Nat} (hi : v i) :
    v.satisfies_fmla (case335.formula.and (Fmla.one [Literal.pos i])) :=
  satisfies_and h (satUnit hi)

private theorem satTwoRestrictions {v : Valuation} (h : v.satisfies_fmla case335.formula)
    {i j : Nat} (hi : v i) (hj : v j) :
    v.satisfies_fmla
      (case335.formula.and ((Fmla.one [Literal.pos i]).and (Fmla.one [Literal.pos j]))) :=
  satisfies_and h (satisfies_and (satUnit hi) (satUnit hj))

private theorem contradiction335 : case335.formula.proof [] := by
  intro v hs
  exact hs.prop _ edge14Clause
    (fun h39 => hs.prop _ edge17Clause
      (fun h48 => case335Color00 v (satTwoRestrictions hs h39 h48))
      (fun h49 => case335Color01 v (satTwoRestrictions hs h39 h49))
      (fun h50 => case335Color02 v (satTwoRestrictions hs h39 h50)))
    (fun h40 => case335Color1 v (satOneRestriction hs h40))
    (fun h41 => case335Color2 v (satOneRestriction hs h41))

/-- Exclusion of the normalized degree partition (3, 3, 5). -/
theorem no335 (χ : Coloring 5) (h : RootData χ 3 3 5)
    (hroot : RootRow χ 3 3) (hswap : SwapOrder χ) : False :=
  contradiction335 (case335.assignment χ) (case335.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no335

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
