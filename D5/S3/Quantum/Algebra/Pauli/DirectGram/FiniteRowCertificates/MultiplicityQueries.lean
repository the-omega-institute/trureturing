/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/MultiplicityQueries
   generality: I
   mirror-B: none(waiver:Internal FiniteRowCertificates/MultiplicityQueries definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Common

/-! Source-only composition of one or two pair permutations.
Elaboration and kernel checking have not run for this proposal. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

theorem row_gram_one_two_values (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (a c b d : CoeffIndex) (h k₀ k₁ : Int)
    (hp : pairPerms p = [(a,c)]) (hq : pairPerms q = [(b,d),(d,b)])
    (hh : S.Hnum D p q = h)
    (h₀ : S.Knum D a b d c = k₀) (h₁ : S.Knum D a d b c = k₁) :
    S.gramNumerator D p q = h + (k₀ + k₁) := by
  unfold CommonGramNumerators.gramNumerator
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, hh, h₀, h₁]

theorem row_gram_two_one_values (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (a c b d : CoeffIndex) (h k₀ k₁ : Int)
    (hp : pairPerms p = [(a,c),(c,a)]) (hq : pairPerms q = [(b,d)])
    (hh : S.Hnum D p q = h)
    (h₀ : S.Knum D a b d c = k₀) (h₁ : S.Knum D c b d a = k₁) :
    S.gramNumerator D p q = h + (k₀ + k₁) := by
  unfold CommonGramNumerators.gramNumerator
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, hh, h₀, h₁]

/-- Arbitrary distinct barred and unbarred pairs; the four index reversals
are the original checker convention, not a self-row specialization. -/
theorem row_gram_two_two_values (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (a c b d : CoeffIndex) (h k₀ k₁ k₂ k₃ : Int)
    (hp : pairPerms p = [(a,c),(c,a)]) (hq : pairPerms q = [(b,d),(d,b)])
    (hh : S.Hnum D p q = h)
    (h₀ : S.Knum D a b d c = k₀) (h₁ : S.Knum D a d b c = k₁)
    (h₂ : S.Knum D c b d a = k₂) (h₃ : S.Knum D c d b a = k₃) :
    S.gramNumerator D p q = h + (k₀ + (k₁ + (k₂ + k₃))) := by
  unfold CommonGramNumerators.gramNumerator
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero, hh, h₀, h₁, h₂, h₃]

theorem row_phase_one_one_values (D : DirectQuarticRaw) (p q : Pair)
    (a c b d : CoeffIndex) (z : GaussianInt)
    (hp : pairPerms p = [(a,c)]) (hq : pairPerms q = [(b,d)])
    (hz : D.phaseTrace4 a b c d = z) : D.quarticCoefficient p q = z := by
  unfold DirectQuarticRaw.quarticCoefficient
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.foldl_cons,
    List.foldl_nil, hz, GaussianInt.add, GaussianInt.zero, zero_add]

theorem row_phase_one_two_values (D : DirectQuarticRaw) (p q : Pair)
    (a c b d : CoeffIndex) (z₀ z₁ : GaussianInt)
    (hp : pairPerms p = [(a,c)]) (hq : pairPerms q = [(b,d),(d,b)])
    (h₀ : D.phaseTrace4 a b c d = z₀) (h₁ : D.phaseTrace4 a d c b = z₁) :
    D.quarticCoefficient p q = ⟨z₀.re + z₁.re, z₀.im + z₁.im⟩ := by
  unfold DirectQuarticRaw.quarticCoefficient
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.foldl_cons,
    List.foldl_nil, h₀, h₁, GaussianInt.add, GaussianInt.zero, zero_add]

theorem row_phase_two_one_values (D : DirectQuarticRaw) (p q : Pair)
    (a c b d : CoeffIndex) (z₀ z₁ : GaussianInt)
    (hp : pairPerms p = [(a,c),(c,a)]) (hq : pairPerms q = [(b,d)])
    (h₀ : D.phaseTrace4 a b c d = z₀) (h₁ : D.phaseTrace4 c b a d = z₁) :
    D.quarticCoefficient p q = ⟨z₀.re + z₁.re, z₀.im + z₁.im⟩ := by
  unfold DirectQuarticRaw.quarticCoefficient
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.foldl_cons,
    List.foldl_nil, h₀, h₁, GaussianInt.add, GaussianInt.zero, zero_add]

theorem row_phase_two_two_values (D : DirectQuarticRaw) (p q : Pair)
    (a c b d : CoeffIndex) (z₀ z₁ z₂ z₃ : GaussianInt)
    (hp : pairPerms p = [(a,c),(c,a)]) (hq : pairPerms q = [(b,d),(d,b)])
    (h₀ : D.phaseTrace4 a b c d = z₀) (h₁ : D.phaseTrace4 a d c b = z₁)
    (h₂ : D.phaseTrace4 c b a d = z₂) (h₃ : D.phaseTrace4 c d a b = z₃) :
    D.quarticCoefficient p q =
      ⟨((z₀.re + z₁.re) + z₂.re) + z₃.re,
        ((z₀.im + z₁.im) + z₂.im) + z₃.im⟩ := by
  unfold DirectQuarticRaw.quarticCoefficient
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.foldl_cons,
    List.foldl_nil, h₀, h₁, h₂, h₃, GaussianInt.add, GaussianInt.zero, zero_add]

theorem row_norm_self_of_multiplicity (p : Pair) (m : Nat)
    (hm : pairMultiplicity p = m) : normNumerator p p = 8 * (m : Int) := by
  simp only [normNumerator, ite_true, hm]

theorem row_norm_of_distinct (p q : Pair) (h : p ≠ q) : normNumerator p q = 0 := by
  simp only [normNumerator, if_neg h]

/-- Join exact phase, norm, denominator and numerator queries for two
permutations on each side. Every numerical premise is proved by a caller. -/
theorem row_coefficient_two_two_of_queries
    (S : CommonGramNumerators) (D : DirectQuarticRaw) (p q : Pair)
    (a c b d : CoeffIndex) (den norm h k₀ k₁ k₂ k₃ : Int)
    (z₀ z₁ z₂ z₃ : GaussianInt)
    (hp : pairPerms p = [(a,c),(c,a)]) (hq : pairPerms q = [(b,d),(d,b)])
    (hden : (S.denominator : Int) = den) (hnorm : normNumerator p q = norm)
    (hh : S.Hnum D p q = h)
    (hk₀ : S.Knum D a b d c = k₀) (hk₁ : S.Knum D a d b c = k₁)
    (hk₂ : S.Knum D c b d a = k₂) (hk₃ : S.Knum D c d b a = k₃)
    (hz₀ : D.phaseTrace4 a b c d = z₀) (hz₁ : D.phaseTrace4 a d c b = z₁)
    (hz₂ : D.phaseTrace4 c b a d = z₂) (hz₃ : D.phaseTrace4 c d a b = z₃)
    (him : ((z₀.im + z₁.im) + z₂.im) + z₃.im = 0)
    (hscalar : den * (norm - (((z₀.re + z₁.re) + z₂.re) + z₃.re)) =
      h + (k₀ + (k₁ + (k₂ + k₃)))) : S.CoefficientIdentity D p q := by
  have hphase := row_phase_two_two_values D p q a c b d z₀ z₁ z₂ z₃
    hp hq hz₀ hz₁ hz₂ hz₃
  have hreal : (D.quarticCoefficient p q).re =
      ((z₀.re + z₁.re) + z₂.re) + z₃.re := congrArg GaussianInt.re hphase
  have himag : (D.quarticCoefficient p q).im = 0 :=
    (congrArg GaussianInt.im hphase).trans him
  exact row_coefficient_of_values S D p q den norm
    (((z₀.re + z₁.re) + z₂.re) + z₃.re) (h + (k₀ + (k₁ + (k₂ + k₃))))
    hden hnorm hreal himag
    (row_gram_two_two_values S D p q a c b d h k₀ k₁ k₂ k₃
      hp hq hh hk₀ hk₁ hk₂ hk₃) hscalar

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
