/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/CachedQueries
   generality: I
   mirror-B: none(waiver:Internal FiniteRowCertificates/CachedQueries definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.MultiplicityQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! Source-only query bundles, consumed by the bounded First065 application. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

/-- Four actual queries reused for every occurrence of the same sorted pair. -/
structure RowPairQueries (D : DirectQuarticRaw) (p : Pair)
    (number code index : Nat) (sign : Int) (perms : List (CoeffIndex × CoeffIndex)) : Prop where
  decode : D.decodePair number = some p
  permutations : pairPerms p = perms
  xor : D.pairXor p = code
  location : D.holoLocations[pairNumber p]! = ⟨index,sign⟩

/-- Two actual queries reused for every occurrence of an ordered pair. -/
structure RowOrderedQueries (D : DirectQuarticRaw) (a c : CoeffIndex)
    (code index : Nat) (sign : Int) : Prop where
  xor : D.orderedXor a c = code
  location : D.mixedLocations[orderedPairNumber a c]! = ⟨index,sign⟩

theorem row_hnum_of_cached_queries (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (np nq code rep i j dim : Nat) (sg tg entry value : Int)
    (pp qp : List (CoeffIndex × CoeffIndex)) (nums : Array Int)
    (hp : RowPairQueries D p np code i sg pp)
    (hq : RowPairQueries D q nq code j tg qp)
    (hm : D.holoMaps[code]!.representative = rep)
    (hd : D.holoGrams[rep]!.dimension = dim)
    (hn : S.holoNumerators[rep]! = nums) (he : nums[i * dim + j]! = entry)
    (hv : sg * tg * entry = value) : S.Hnum D p q = value :=
  (row_hnum_of_queries S D p q code rep i j dim sg tg entry nums
    hp.xor hq.xor hm hp.location hq.location hd hn he).trans hv

theorem row_knum_of_cached_queries (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (a c b d : CoeffIndex) (code rep i j dim : Nat) (sg tg entry value : Int)
    (nums : Array Int) (hp : RowOrderedQueries D a c code i sg)
    (hq : RowOrderedQueries D b d code j tg)
    (hm : D.mixedMaps[code]!.representative = rep)
    (hd : D.mixedGrams[rep]!.dimension = dim)
    (hn : S.mixedNumerators[rep]! = nums) (he : nums[i * dim + j]! = entry)
    (hv : sg * tg * entry = value) : S.Knum D a c b d = value :=
  (row_knum_of_queries S D a c b d code rep i j dim sg tg entry nums
    hp.xor hq.xor hm hp.location hq.location hd hn he).trans hv

/-- A whole phase query is still an actual closed quarticCoefficient equality;
the large integer Gram computation is supplied independently. -/
theorem row_coefficient_of_phase_gram_values
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (p q : Pair)
    (den norm real gram : Int) (hd : (S.denominator : Int) = den)
    (hn : normNumerator p q = norm) (hz : D.quarticCoefficient p q = ⟨real,0⟩)
    (hg : S.gramNumerator D p q = gram) (hs : den * (norm - real) = gram) :
    S.CoefficientIdentity D p q := by
  exact row_coefficient_of_values S D p q den norm real gram hd hn
    (congrArg GaussianInt.re hz) (congrArg GaussianInt.im hz) hg hs

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
