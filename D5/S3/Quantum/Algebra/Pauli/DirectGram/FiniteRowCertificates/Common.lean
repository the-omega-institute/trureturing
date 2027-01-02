/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteRowCertificates/Common
   generality: I
   mirror-B: none(waiver:Internal FiniteRowCertificates/Common definitions or conditional support imported on the Consumer proof path; no independent exposition claim.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: none
   digest: Parameterized definitions and conditional proof composition; no fixed numerical certificate is asserted by this source role. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticIntLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/-! Source-only proposal: generic query and finite-row proof composition.
Elaboration and kernel checking have not run for this overlay. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

/-- One first-coordinate branch; unsorted coordinates are vacuous. -/
def integerRowAt (a c : CoeffIndex) : Bool :=
  if h : a ≤ c then
    checkIntSupportedRow integerGrams directData ⟨(a,c),h⟩
  else true

/-- The corresponding exact pair-coverage branch. -/
def pairCoverageAt (a c : CoeffIndex) : Bool :=
  if h : a ≤ c then checkPairCoverage directData ⟨(a,c),h⟩ else true

/-- Keep the function argument to the finite fold independent of literal reduction. -/
def rowColumnCheck (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) (n : Nat) : Bool :=
  match D.decodePair n with
  | none => false
  | some q => decide (S.CoefficientIdentity D p q)

theorem row_columns_fold (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p : Pair) (columns : Array Nat) :
    checkIntRowColumns S D p columns =
      allFin columns.size (fun k => rowColumnCheck S D p columns[k.val]!) := rfl

theorem row_decoded_column (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (n : Nat) (hd : D.decodePair n = some q)
    (hc : S.CoefficientIdentity D p q) : rowColumnCheck S D p n = true := by
  unfold rowColumnCheck
  rw [hd]
  exact decide_eq_true hc

theorem row_anyFin_of_witness : ∀ n (f : Fin n → Bool) (i : Fin n),
    f i = true → anyFin n f = true := by
  intro n
  induction n with
  | zero =>
    intro f i h
    exact Fin.elim0 i
  | succ n ih =>
    intro f i h
    have hw : f 0 = true ∨ anyFin n (fun j => f j.succ) = true := by
      refine Fin.cases ?_ ?_ i h
      · intro hzero
        exact Or.inl hzero
      · intro j hj
        exact Or.inr (ih (fun k => f k.succ) j hj)
    simpa only [anyFin, Bool.or_eq_true_eq_eq_true_or_eq_true] using hw

theorem row_coverage_of_columns (D : DirectQuarticRaw) (q : Pair)
    (columns : Array Nat)
    (hcolumns : D.holoPairsByXor[D.pairXor q]! = columns)
    (k : Fin columns.size) (hq : D.decodePair columns[k.val]! = some q) :
    checkPairCoverage D q = true := by
  unfold checkPairCoverage
  rw [hcolumns]
  exact row_anyFin_of_witness columns.size _ k (decide_eq_true hq)

/-- Use an actual optional lookup, preserving the total default semantics. -/
theorem row_array_entry_of_query {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs[i]? = some v) : xs[i]! = v := by
  rw [getElem!_def, h]

/-- List optional lookup avoids a non-tail-recursive size computation on a literal. -/
theorem row_array_entry_of_list_query {α : Type*} [Inhabited α]
    (xs : Array α) (i : Nat) (v : α) (h : xs.toList[i]? = some v) :
    xs[i]! = v := by
  apply row_array_entry_of_query
  rw [← Array.getElem?_toList]
  exact h

theorem row_decode_of_list_query (D : DirectQuarticRaw) (n : Nat) (p : Pair)
    (h : D.sortedPairs.toList[n]? = some (p.val.1.val, p.val.2.val)) :
    D.decodePair n = some p := by
  rcases p with ⟨⟨a,c⟩,hac⟩
  have hquery : D.sortedPairs[n]? = some (a.val,c.val) := by
    rw [← Array.getElem?_toList]
    exact h
  obtain ⟨hn,hv⟩ := Array.getElem_of_getElem? hquery
  have hacv : a.val ≤ c.val := hac
  simp only [DirectQuarticRaw.decodePair, dif_pos hn, hv,
    dif_pos a.isLt, dif_pos c.isLt, dif_pos hacv]

/-- Normalize one holomorphic query before touching its selected numerator entry. -/
theorem row_hnum_of_queries (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (code rep i j dim : Nat) (sg tg v : Int) (nums : Array Int)
    (hp : D.pairXor p = code) (hq : D.pairXor q = code)
    (hm : D.holoMaps[code]!.representative = rep)
    (hl : D.holoLocations[pairNumber p]! = ⟨i,sg⟩)
    (hr : D.holoLocations[pairNumber q]! = ⟨j,tg⟩)
    (hdim : D.holoGrams[rep]!.dimension = dim)
    (hnums : S.holoNumerators[rep]! = nums)
    (hentry : nums[i * dim + j]! = v) :
    S.Hnum D p q = sg * tg * v := by
  simp only [CommonGramNumerators.Hnum, hp, hq, ite_true,
    hm, hl, hr, hdim, hnums, hentry]

/-- The same query decomposition for an arbitrary mixed coefficient. -/
theorem row_knum_of_queries (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (a c b d : CoeffIndex) (code rep i j dim : Nat) (sg tg v : Int)
    (nums : Array Int)
    (hp : D.orderedXor a c = code) (hq : D.orderedXor b d = code)
    (hm : D.mixedMaps[code]!.representative = rep)
    (hl : D.mixedLocations[orderedPairNumber a c]! = ⟨i,sg⟩)
    (hr : D.mixedLocations[orderedPairNumber b d]! = ⟨j,tg⟩)
    (hdim : D.mixedGrams[rep]!.dimension = dim)
    (hnums : S.mixedNumerators[rep]! = nums)
    (hentry : nums[i * dim + j]! = v) :
    S.Knum D a c b d = sg * tg * v := by
  simp only [CommonGramNumerators.Knum, hp, hq, ite_true,
    hm, hl, hr, hdim, hnums, hentry]

theorem row_gram_singletons (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (a c b d : CoeffIndex)
    (hp : pairPerms p = [(a,c)]) (hq : pairPerms q = [(b,d)]) :
    S.gramNumerator D p q = S.Hnum D p q + S.Knum D a b d c := by
  unfold CommonGramNumerators.gramNumerator
  simp only [hp, hq, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.sum_cons, List.sum_nil,
    add_zero]

theorem row_gram_singleton_values (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (a c b d : CoeffIndex) (h k : Int)
    (hp : pairPerms p = [(a,c)]) (hq : pairPerms q = [(b,d)])
    (hh : S.Hnum D p q = h) (hk : S.Knum D a b d c = k) :
    S.gramNumerator D p q = h + k := by
  rw [row_gram_singletons S D p q a c b d hp hq, hh, hk]

/-- Compose already proved actual values in a generic body, rather than
rewriting a closed literal Gram expression during every application. -/
theorem row_coefficient_of_values (S : CommonGramNumerators) (D : DirectQuarticRaw)
    (p q : Pair) (den norm real gram : Int)
    (hden : (S.denominator : Int) = den)
    (hnorm : normNumerator p q = norm)
    (hreal : (D.quarticCoefficient p q).re = real)
    (himag : (D.quarticCoefficient p q).im = 0)
    (hgram : S.gramNumerator D p q = gram)
    (hscalar : den * (norm - real) = gram) : S.CoefficientIdentity D p q := by
  refine ⟨himag, ?_⟩
  rw [hden, hnorm, hreal, hgram]
  exact hscalar

theorem integerRowAt_of_checked (a c : CoeffIndex) (h : a ≤ c)
    (hc : checkIntSupportedRow integerGrams directData ⟨(a,c),h⟩ = true) :
    integerRowAt a c = true := by
  unfold integerRowAt
  rw [dif_pos h]
  exact hc

theorem pairCoverageAt_of_checked (a c : CoeffIndex) (h : a ≤ c)
    (hc : checkPairCoverage directData ⟨(a,c),h⟩ = true) :
    pairCoverageAt a c = true := by
  unfold pairCoverageAt
  rw [dif_pos h]
  exact hc

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
