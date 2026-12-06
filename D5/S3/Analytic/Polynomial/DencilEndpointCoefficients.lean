/- GID: D5/S3/Analytic/Polynomial/DencilEndpointCoefficients
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/Polynomial/DencilEndpointFinite23.odd_endpoint_minimum_le_23; instance=D5/S3/Analytic/Polynomial/DencilEndpointFinite.degree_5_checked
   digest: Dense integer coefficient recurrence for Dencil's endpoint certificate. -/
import D5.S3.Analytic.Polynomial.DencilEndpointCertificate

/-! Dense prefixes for the parameter and comparison polynomials in the endpoint certificate. -/

open Finset Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

/-- The coefficient at an index outside the stored prefix is read as zero. -/
private def readCoeff (p : Array ℤ) (i : ℕ) : ℤ := p.toList.getD i 0

private theorem readCoeff_eq_getD (p : Array ℤ) (i : ℕ) : readCoeff p i = p.getD i 0 := by
  simp [readCoeff, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

def tabulate {α : Type} (width : ℕ) (f : ℕ → α) : Array α :=
  ((List.range width).map f).toArray

private theorem get_tabulate {α : Type} {width i : ℕ} (f : ℕ → α) (fallback : α)
    (hi : i < width) : (tabulate width f).getD i fallback = f i := by
  simp [tabulate, Array.getD_eq_getD_getElem?, List.getElem?_range hi]

private theorem getList_tabulate {α : Type} {width i : ℕ} (f : ℕ → α) (fallback : α)
    (hi : i < width) : (tabulate width f).toList.getD i fallback = f i := by
  simp [tabulate, List.getD_eq_getElem?_getD, List.getElem?_range hi]

private theorem read_tabulate {width i : ℕ} (f : ℕ → ℤ) (hi : i < width) :
    readCoeff (tabulate width f) i = f i :=
  (readCoeff_eq_getD _ _).trans (get_tabulate f 0 hi)

private def Matches (width : ℕ) (a : Array ℤ) (p : ℤ[X]) : Prop :=
  ∀ i < width, readCoeff a i = p.coeff i

private def sumRange (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | count + 1 => sumRange f count + f count

private theorem sumRange_eq (f : ℕ → ℤ) (count : ℕ) :
    sumRange f count = ∑ i ∈ range count, f i := by
  induction count with
  | zero => simp [sumRange]
  | succ count ih => rw [sumRange, ih, sum_range_succ]

private def constant (width : ℕ) (c : ℤ) : Array ℤ :=
  tabulate width fun i ↦ if i = 0 then c else 0

private theorem matches_constant (width : ℕ) (c : ℤ) :
    Matches width (constant width c) (C c) := by
  intro i hi
  rw [constant, read_tabulate _ hi, coeff_C]

private def scaleCoeffs (width : ℕ) (c : ℤ) (p : Array ℤ) : Array ℤ :=
  tabulate width fun i ↦ c * readCoeff p i

private theorem matches_scale {width : ℕ} {a : Array ℤ} {p : ℤ[X]}
    (h : Matches width a p) (c : ℤ) :
    Matches width (scaleCoeffs width c a) (C c * p) := by
  intro i hi
  rw [scaleCoeffs, read_tabulate _ hi, coeff_C_mul, h i hi]

private def subCoeffs (width : ℕ) (p q : Array ℤ) : Array ℤ :=
  tabulate width fun i ↦ readCoeff p i - readCoeff q i

private theorem matches_sub {width : ℕ} {a b : Array ℤ} {p q : ℤ[X]}
    (hp : Matches width a p) (hq : Matches width b q) :
    Matches width (subCoeffs width a b) (p - q) := by
  intro i hi
  rw [subCoeffs, read_tabulate _ hi, coeff_sub, hp i hi, hq i hi]

-- The reversed prefix aligns the second coefficient list with each convolution index.
private def reversedCoeffs (q : List ℤ) : ℕ → List ℤ
  | 0 => []
  | count + 1 => q.getD count 0 :: reversedCoeffs q count

private def dotCoeffs : List ℤ → List ℤ → ℤ
  | p :: ps, q :: qs => p * q + dotCoeffs ps qs
  | _, _ => 0

private theorem dotCoeffs_reversed (p q : List ℤ) (count : ℕ) :
    dotCoeffs p (reversedCoeffs q count) =
      ∑ j ∈ range count, p.getD j 0 * q.getD (count - 1 - j) 0 := by
  induction count generalizing p with
  | zero => cases p <;> simp [dotCoeffs, reversedCoeffs]
  | succ count ih =>
    cases p with
    | nil => simp [dotCoeffs]
    | cons a p =>
      rw [reversedCoeffs, dotCoeffs, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.succ_sub_one, Nat.sub_zero]
      rw [add_comm, ih]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show count - (j + 1) = count - 1 - j by omega]

def mulCoeffs (width : ℕ) (p q : Array ℤ) : Array ℤ :=
  tabulate width fun i ↦ dotCoeffs p.toList (reversedCoeffs q.toList (i + 1))

private theorem matches_mul {width : ℕ} {a b : Array ℤ} {p q : ℤ[X]}
    (hp : Matches width a p) (hq : Matches width b q) :
    Matches width (mulCoeffs width a b) (p * q) := by
  intro i hi
  rw [mulCoeffs, read_tabulate _ hi, dotCoeffs_reversed, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [Nat.add_sub_cancel]
  change readCoeff a j * readCoeff b (i - j) = _
  rw [hp j (by omega), hq (i - j) (by omega)]

-- Carry the previous coefficient so each linear factor takes one pass over the input.
private def mulLinearList (c d : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | 0, _, _ => []
  | width + 1, previous, p =>
    let current := p.headD 0
    (c * current + d * previous) :: mulLinearList c d width current p.tail

private theorem getD_mulLinearList (c d : ℤ) {width i : ℕ}
    (previous : ℤ) (p : List ℤ) (hi : i < width) :
    (mulLinearList c d width previous p).getD i 0 =
      c * p.getD i 0 + d * (match i with | 0 => previous | j + 1 => p.getD j 0) := by
  induction width generalizing i p previous with
  | zero => omega
  | succ width ih =>
    cases i with
    | zero => cases p <;> rfl
    | succ i =>
      simp only [mulLinearList, List.getD_cons_succ]
      rw [ih _ _ (by omega)]
      cases p <;> cases i <;> rfl

private def mulLinear (width : ℕ) (c d : ℤ) (p : Array ℤ) : Array ℤ :=
  (mulLinearList c d width 0 p.toList).toArray

private theorem matches_mulLinear {width : ℕ} {a : Array ℤ} {p : ℤ[X]}
    (hp : Matches width a p) (c d : ℤ) :
    Matches width (mulLinear width c d a) ((C c + C d * X) * p) := by
  intro i hi
  change (mulLinearList c d width 0 a.toList).getD i 0 = _
  rw [getD_mulLinearList c d 0 a.toList hi, add_mul, coeff_add, coeff_C_mul,
    mul_assoc, coeff_C_mul, mul_comm X p]
  change c * readCoeff a i + d * (match i with | 0 => 0 | j + 1 => readCoeff a j) = _
  rw [hp i hi]
  cases i with
  | zero => simp
  | succ i => simp only [coeff_mul_X, hp i (by omega)]

private def linearProduct (width : ℕ) (f : ℕ → ℤ × ℤ) : ℕ → Array ℤ
  | 0 => constant width 1
  | count + 1 => mulLinear width (f count).1 (f count).2 (linearProduct width f count)

private theorem matches_linearProduct (width : ℕ) (f : ℕ → ℤ × ℤ) (count : ℕ) :
    Matches width (linearProduct width f count)
      (∏ j ∈ range count, (C (f j).1 + C (f j).2 * X)) := by
  induction count with
  | zero => simpa [linearProduct] using matches_constant width 1
  | succ count ih =>
    rw [linearProduct, prod_range_succ, mul_comm]
    exact matches_mulLinear ih _ _

private def denominatorFactors (width n start count : ℕ) : Array ℤ :=
  linearProduct width (fun i ↦
    let p := (n - 1 - (start + i) : ℕ)
    ((p : ℤ), (p : ℤ) + 1)) count

private theorem matches_denominatorFactors (width n start count : ℕ) :
    Matches width (denominatorFactors width n start count) (factors n start count) :=
  matches_linearProduct _ _ _

def denominatorCoeffs (width n : ℕ) : Array ℤ :=
  scaleCoeffs width n.factorial (denominatorFactors width n 0 (n - 1))

private theorem matches_denominator (width n : ℕ) :
    Matches width (denominatorCoeffs width n) (commonDenominator n) :=
  matches_scale (matches_denominatorFactors width n 0 (n - 1)) _

private def normalizedCoeffs (width n m : ℕ) : Array ℤ :=
  scaleCoeffs width (((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ)) <|
    linearProduct width (fun i ↦
      let a : ℤ := (n - (i + 3) : ℕ)
      (a * ((i : ℤ) + 2), a * ((i : ℤ) + 1))) m

private theorem matches_normalized (width n m : ℕ) :
    Matches width (normalizedCoeffs width n m) (normalizedNumerator n m) := by
  unfold normalizedCoeffs normalizedNumerator
  apply matches_scale
  have h := matches_linearProduct width (fun i ↦
    let a : ℤ := (n - (i + 3) : ℕ)
    (a * ((i : ℤ) + 2), a * ((i : ℤ) + 1))) m
  convert h using 1
  apply prod_congr rfl
  intro i _
  let a : ℤ := (n - (i + 3) : ℕ)
  change C a * (C ((i : ℤ) + 2) + C ((i : ℤ) + 1) * X) =
    C (a * ((i : ℤ) + 2)) + C (a * ((i : ℤ) + 1)) * X
  rw [mul_add, ← mul_assoc (C a), ← C_mul, ← C_mul]

private def scaleFactors (width n j : ℕ) : Array ℤ :=
  scaleCoeffs width (n.factorial / j.factorial : ℕ)
    (denominatorFactors width n (j - 1) (n - j))

private theorem matches_scaleFactors (width n j : ℕ) :
    Matches width (scaleFactors width n j) (coefficientScale n j) :=
  matches_scale (matches_denominatorFactors width n (j - 1) (n - j)) _

def clearedNormalizedCoeffs (width n j : ℕ) : Array ℤ :=
  mulCoeffs width (mulLinear width 1 1 (mulLinear width 1 1 (scaleFactors width n j)))
    (normalizedCoeffs width n (j - 3))

private theorem matches_clearedNormalized (width n j : ℕ) :
    Matches width (clearedNormalizedCoeffs width n j) (clearedNormalized n j) := by
  have h := matches_mul
    (matches_mulLinear (matches_mulLinear (matches_scaleFactors width n j) 1 1) 1 1)
    (matches_normalized width n (j - 3))
  simpa [clearedNormalizedCoeffs, clearedNormalized, pow_two, mul_left_comm, mul_assoc] using h

def clearedRatioCoeffs (width n j : ℕ) : Array ℤ :=
  mulCoeffs width (mulLinear width 0 1 (scaleFactors width n j))
    (if j = 2 then constant width (n - 1 : ℕ) else normalizedCoeffs width n (j - 3))

private theorem matches_clearedRatio (width n j : ℕ) :
    Matches width (clearedRatioCoeffs width n j) (clearedRatio n j) := by
  unfold clearedRatioCoeffs clearedRatio
  have h := matches_mulLinear (matches_scaleFactors width n j) 0 1
  simp only [map_zero, map_one, one_mul, zero_add, mul_comm X] at h
  refine matches_mul h ?_
  split
  · exact matches_constant _ _
  · exact matches_normalized _ _ _

private def sumCoeffs (width : ℕ) (f : ℕ → Array ℤ) : ℕ → Array ℤ
  | 0 => constant width 0
  | count + 1 =>
    let sum := sumCoeffs width f count
    let next := f count
    tabulate width fun i ↦ readCoeff sum i + readCoeff next i

private theorem matches_sum {width count : ℕ} {f : ℕ → Array ℤ} {p : ℕ → ℤ[X]}
    (h : ∀ j < count, Matches width (f j) (p j)) :
    Matches width (sumCoeffs width f count) (∑ j ∈ range count, p j) := by
  induction count with
  | zero => simpa [sumCoeffs] using matches_constant width 0
  | succ count ih =>
    intro i hi
    have hprev := ih (fun j hj ↦ h j (by omega)) i hi
    rw [sumCoeffs, read_tabulate _ hi, sum_range_succ, coeff_add, hprev, h count (by omega) i hi]

private def lagCoeffs (width n k : ℕ) (denominator : Array ℤ)
    (ratios normalized : Array (Array ℤ)) : Array ℤ :=
  subCoeffs width (mulCoeffs width denominator (normalized.toList.getD (k + 1) #[]))
    (sumCoeffs width (fun j ↦
      mulCoeffs width (ratios.toList.getD (j + 2) #[])
        (normalized.toList.getD (j + 2 + k) #[])) (n - (k + 1)))

private theorem matches_lag {width n k : ℕ} {denominator : Array ℤ}
    {ratios normalized : Array (Array ℤ)}
    (hd : Matches width denominator (commonDenominator n))
    (hr : ∀ j ≤ n, Matches width (ratios.toList.getD j #[]) (clearedRatio n j))
    (hn : ∀ j ≤ n, Matches width (normalized.toList.getD j #[]) (clearedNormalized n j))
    (hk : k < n) :
    Matches width (lagCoeffs width n k denominator ratios normalized) (clearedLag n k) :=
  matches_sub (matches_mul hd (hn _ (by omega)))
    (matches_sum fun _ _ ↦ matches_mul (hr _ (by omega)) (hn _ (by omega)))

def weightCoeffs (width n k : ℕ) (denominator : Array ℤ)
    (ratios normalized : Array (Array ℤ)) : Array ℤ :=
  if 0 < k then
    scaleCoeffs width ((k : ℤ) + 1) (lagCoeffs width n (k + 1) denominator ratios normalized)
  else constant width 0

private theorem matches_weight {width n k : ℕ} {denominator : Array ℤ}
    {ratios normalized : Array (Array ℤ)}
    (hd : Matches width denominator (commonDenominator n))
    (hr : ∀ j ≤ n, Matches width (ratios.toList.getD j #[]) (clearedRatio n j))
    (hn : ∀ j ≤ n, Matches width (normalized.toList.getD j #[]) (clearedNormalized n j))
    (hk : k < n - 1) :
    Matches width (weightCoeffs width n k denominator ratios normalized) (endpointWeights n k) := by
  by_cases h : 0 < k
  · simpa [weightCoeffs, endpointWeights, h] using
      matches_scale (matches_lag hd hr hn (k := k + 1) (by omega)) ((k : ℤ) + 1)
  · simpa [weightCoeffs, endpointWeights, h] using matches_constant width 0

/-- Two successive coefficient prefixes for the shifted Chebyshev recurrence. -/
def chebyshevPair (width : ℕ) : ℕ → Array ℤ × Array ℤ
  | 0 => (constant width 1, mulLinear width (-2) 4 (constant width 1))
  | k + 1 =>
    let (previous, current) := chebyshevPair width k
    (current, subCoeffs width (mulLinear width (-2) 4 current) previous)

private noncomputable def shiftedChebyshev (k : ℕ) : ℤ[X] :=
  (Polynomial.Chebyshev.U ℤ (k : ℤ)).comp (C 2 * X - 1)

private theorem shiftedMultiplier :
    (2 : ℤ[X]).comp (C 2 * X - 1) * (C 2 * X - 1) = C (-2) + C 4 * X := by
  rw [show (2 : ℤ[X]) = C (2 : ℤ) by norm_num, C_comp]
  rw [mul_sub, ← mul_assoc, ← C_mul, mul_one, sub_eq_add_neg, ← map_neg, add_comm]
  norm_num

private theorem shiftedChebyshev_succ_succ (k : ℕ) :
    shiftedChebyshev (k + 2) =
      (C (-2) + C 4 * X) * shiftedChebyshev (k + 1) - shiftedChebyshev k := by
  simp only [shiftedChebyshev, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Polynomial.Chebyshev.U_add_two, sub_comp, mul_comp, X_comp]
  rw [shiftedMultiplier]

private theorem matches_chebyshevPair (width k : ℕ) :
    Matches width (chebyshevPair width k).1 (shiftedChebyshev k) ∧
    Matches width (chebyshevPair width k).2 (shiftedChebyshev (k + 1)) := by
  induction k with
  | zero =>
    constructor
    · simpa [chebyshevPair, shiftedChebyshev, Polynomial.Chebyshev.U_zero] using
        matches_constant width 1
    · have h := matches_mulLinear (matches_constant width 1) (-2) 4
      have h₁ : shiftedChebyshev 1 = C (-2) + C 4 * X := by
        simp only [shiftedChebyshev, Nat.cast_one, Polynomial.Chebyshev.U_one, mul_comp, X_comp]
        exact shiftedMultiplier
      simpa [chebyshevPair, h₁] using h
  | succ k ih =>
    exact ⟨ih.2, shiftedChebyshev_succ_succ k ▸
      matches_sub (matches_mulLinear ih.2 (-2) 4) ih.1⟩

def endpointTerms (n : ℕ) : Array (Array ℤ × Array ℤ) :=
  let width := 2 * n - 1
  let denominator := denominatorCoeffs width n
  let ratios := tabulate (n + 1) (clearedRatioCoeffs width n)
  let normalized := tabulate (n + 1) (clearedNormalizedCoeffs width n)
  tabulate (n - 1) fun k ↦
    (weightCoeffs width n k denominator ratios normalized, (chebyshevPair n k).1)

private theorem endpointTerms_get {n k : ℕ} (hk : k < n - 1) :
    Matches (2 * n - 1) ((endpointTerms n).getD k (#[], #[])).1 (endpointWeights n k) ∧
    ((endpointTerms n).getD k (#[], #[])).2 = (chebyshevPair n k).1 := by
  rw [endpointTerms, get_tabulate _ _ hk]
  refine ⟨matches_weight (matches_denominator _ _) ?_ ?_ hk, rfl⟩
  · intro j hj
    rw [getList_tabulate _ _ (Nat.lt_succ_of_le hj)]
    exact matches_clearedRatio _ _ _
  · intro j hj
    rw [getList_tabulate _ _ (Nat.lt_succ_of_le hj)]
    exact matches_clearedNormalized _ _ _

def endpointDenominatorSquare (n : ℕ) : Array ℤ :=
  let width := 2 * n - 1
  let denominator := denominatorCoeffs width n
  mulCoeffs width denominator denominator

def marginCoefficients (n i : ℕ) (denominatorSquare : Array ℤ)
    (terms : Array (Array ℤ × Array ℤ)) : Array ℤ :=
  tabulate (n - 2) fun j ↦
    2500 * sumRange (fun k ↦
      let (weight, chebyshev) := terms.getD k (#[], #[])
      readCoeff weight i * readCoeff chebyshev (j + 1)) (n - 1) -
    (if j = 0 then readCoeff denominatorSquare i else 0)

/-- Coefficients of the margin rows in ascending powers of the comparison
variable. The parameter index is bounded by `2 * n - 1`. -/
private def endpointMarginCoefficients (n i : ℕ) : Array ℤ :=
  marginCoefficients n i (endpointDenominatorSquare n) (endpointTerms n)

/-- The dense recurrence computes every coefficient used by the Bernstein
certificate for the parameter and comparison variables. -/
private theorem endpointMarginCoefficients_eq {n i j : ℕ}
    (hi : i < 2 * n - 1) (hj : j < n - 2) :
    (endpointMarginCoefficients n i).getD j 0 = (endpointMarginRow n i).coeff j := by
  rw [← readCoeff_eq_getD]
  unfold endpointMarginCoefficients marginCoefficients endpointMarginRow endpointPowerRow
  rw [read_tabulate _ hj, sumRange_eq, coeff_sub, coeff_C_mul, finsetSum_coeff, coeff_C]
  have hd := matches_mul (matches_denominator (2 * n - 1) n)
    (matches_denominator (2 * n - 1) n) i hi
  rw [← pow_two] at hd
  simp only [endpointDenominatorSquare, hd]
  have he : (∑ k ∈ range (n - 1), let (weight, chebyshev) := (endpointTerms n).getD k (#[], #[])
        readCoeff weight i * readCoeff chebyshev (j + 1)) =
      ∑ k ∈ range (n - 1), (C ((endpointWeights n k).coeff i) *
        chebyshevSecantNumerator k).coeff j := by
    apply sum_congr rfl
    intro k hk
    rw [coeff_C_mul]
    change readCoeff ((endpointTerms n).getD k (#[], #[])).1 i *
      readCoeff ((endpointTerms n).getD k (#[], #[])).2 (j + 1) = _
    obtain ⟨hw, hc⟩ := endpointTerms_get (mem_range.mp hk)
    rw [hw i hi, hc, (matches_chebyshevPair n k).1 (j + 1) (by omega)]
    rw [chebyshevSecantNumerator, coeff_divX, shiftedChebyshev]
  rw [he]
  simp

def marginBernstein (n scale : ℕ) (row : Array ℤ) (j : ℕ) : ℤ :=
  sumRange (fun k ↦
    readCoeff row k * (Nat.fast_choose j k : ℤ) *
      ((scale / Nat.fast_choose (n - 3) k : ℕ) : ℤ)) (n - 2)

/-- Scaled Bernstein coefficients computed from the dense margin rows. -/
private def endpointMarginBernstein (n scale i : ℕ) : ℕ → ℤ :=
  marginBernstein n scale (endpointMarginCoefficients n i)

/-- The dense verifier uses the same row as the polynomial certificate. -/
private theorem endpointMarginBernstein_eq {n i : ℕ} (hn : 3 ≤ n)
    (hi : i < 2 * n - 1) (scale j : ℕ) :
    endpointMarginBernstein n scale i j =
      integerBernstein (n - 3) scale j (endpointMarginRow n i) := by
  unfold endpointMarginBernstein marginBernstein integerBernstein
  rw [sumRange_eq, show n - 3 + 1 = n - 2 by omega]
  simp only [← Nat.choose_eq_fast_choose]
  apply sum_congr rfl
  intro k hk
  rw [show readCoeff (endpointMarginCoefficients n i) k =
    (endpointMarginRow n i).coeff k from
      (readCoeff_eq_getD _ _).trans (endpointMarginCoefficients_eq hi (mem_range.mp hk))]

/-- Certificates checked using the generated rows imply the endpoint comparison. -/
private theorem endpoint_minimum_of_dense_rows {n scale : ℕ} (hn : 3 ≤ n)
    (hs : 0 < scale) (hdiv : ∀ k ≤ n - 3, (n - 3).choose k ∣ scale)
    (hrows : ∀ i < 2 * n - 1, IntegerBernsteinCertificate (n - 3)
      (endpointMarginBernstein n scale i))
    {α x : ℝ} (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  apply endpoint_minimum_of_integer_rows hn hs hdiv _ hα hα₂ hx₀ hx₁
  intro i hi
  rw [← funext (endpointMarginBernstein_eq hn hi scale)]
  exact hrows i hi

/-! The de Casteljau triangle shares the intermediate sums between the two
children. Only the entries with `i + level ≤ d` are used from each level. -/

private def triangle (width : ℕ) (row : Array ℤ) : ℕ → Array (Array ℤ)
  | 0 => #[row]
  | level + 1 =>
    let levels := triangle width row level
    let previous := levels.getD level #[]
    levels.push (tabulate width fun i ↦ readCoeff previous i + readCoeff previous (i + 1))

private theorem triangle_size (width : ℕ) (row : Array ℤ) (level : ℕ) :
    (triangle width row level).size = level + 1 := by
  induction level with
  | zero => rfl
  | succ level ih => simp [triangle, ih]

private theorem triangle_read {d level i : ℕ} {row : Array ℤ} {c : ℕ → ℤ}
    (hrow : ∀ j ≤ d, readCoeff row j = c j) (hi : i + level ≤ d) :
    readCoeff ((triangle (d + 1) row level).getD level #[]) i =
      adjacentSumIterate c level i := by
  induction level generalizing i with
  | zero => simpa [triangle, adjacentSumIterate] using hrow i (by omega)
  | succ level ih =>
    rw [triangle]
    have hlast : (triangle (d + 1) row level).size = level + 1 := triangle_size _ _ _
    have hget {a : Array ℤ} :
        ((triangle (d + 1) row level).push a).getD (level + 1) #[] = a := by
      rw [← hlast, Array.getD_eq_getD_getElem?, Array.getElem?_push_size]
      rfl
    rw [hget, read_tabulate _ (by omega), adjacentSumIterate, ih (by omega), ih (by omega)]

private theorem triangle_read_of_le {width level last : ℕ} {row : Array ℤ} (h : level ≤ last) :
    (triangle width row last).getD level #[] = (triangle width row level).getD level #[] := by
  induction last with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ last ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · rfl
    · rw [triangle]
      have hlt : level < (triangle width row last).size := by rwa [triangle_size]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlt]
      simpa only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt] using ih (by omega)

def splitRow (d : ℕ) (row : Array ℤ) : Array ℤ × Array ℤ :=
  let levels := triangle (d + 1) row d
  (tabulate (d + 1) fun i ↦ 2^(d - i) * readCoeff (levels.getD i #[]) 0,
   tabulate (d + 1) fun i ↦ 2^i * readCoeff (levels.getD (d - i) #[]) i)

private theorem splitRow_matches {d : ℕ} {row : Array ℤ} {c : ℕ → ℤ}
    (hrow : ∀ j ≤ d, readCoeff row j = c j) :
    (∀ i ≤ d, readCoeff (splitRow d row).1 i = midpointRow d false c i) ∧
    (∀ i ≤ d, readCoeff (splitRow d row).2 i = midpointRow d true c i) := by
  constructor <;> intro i hi
  · rw [splitRow, read_tabulate _ (by omega), triangle_read_of_le hi,
      triangle_read hrow (by omega)]
    rfl
  · rw [splitRow, read_tabulate _ (by omega), triangle_read_of_le (Nat.sub_le _ _),
      triangle_read hrow (by omega)]
    rfl

def rowNonneg (d : ℕ) (row : Array ℤ) : Bool :=
  (List.range (d + 1)).all fun i ↦ decide (0 ≤ readCoeff row i)

private theorem rowNonneg_sound {d : ℕ} {row : Array ℤ} {c : ℕ → ℤ}
    (hrow : ∀ j ≤ d, readCoeff row j = c j) (h : rowNonneg d row = true) :
    IntegerBernsteinCertificate d c := by
  apply IntegerBernsteinCertificate.row
  intro i hi
  have hnonneg := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simpa only [hrow i hi, decide_eq_true_eq] using hnonneg

def checkRow (d : ℕ) : ℕ → Array ℤ → Bool
  | 0, row => rowNonneg d row
  | fuel + 1, row =>
    rowNonneg d row ||
      (let (left, right) := splitRow d row
       checkRow d fuel left && checkRow d fuel right)

private theorem checkRow_sound {d fuel : ℕ} {row : Array ℤ} {c : ℕ → ℤ}
    (hrow : ∀ j ≤ d, readCoeff row j = c j) (h : checkRow d fuel row = true) :
    IntegerBernsteinCertificate d c := by
  induction fuel generalizing row c with
  | zero => exact rowNonneg_sound hrow h
  | succ fuel ih =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact rowNonneg_sound hrow h
    · have hm := splitRow_matches hrow
      have hc : checkRow d fuel (splitRow d row).1 = true ∧
          checkRow d fuel (splitRow d row).2 = true := Bool.and_eq_true_iff.mp h
      exact .bisect (ih hm.1 hc.1) (ih hm.2 hc.2)

/-- Check all parameter rows with dyadic subdivision of depth at most `fuel`. -/
def checkEndpointMinimum (n fuel : ℕ) : Bool :=
  let d := n - 3
  let denominatorSquare := endpointDenominatorSquare n
  let terms := endpointTerms n
  (List.range (2 * n - 1)).all fun i ↦
    let powerRow := marginCoefficients n i denominatorSquare terms
    checkRow d fuel (tabulate (d + 1) (marginBernstein n d.factorial powerRow))

/-- A successful integer check proves the comparison on both full source intervals. -/
theorem endpoint_minimum_of_check {n fuel : ℕ} (hn : 3 ≤ n)
    (h : checkEndpointMinimum n fuel = true)
    {α x : ℝ} (hα : 1 < α) (hα₂ : α ≤ 2) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    (Q α n).eval (-1) ≤ (Q α n).eval x := by
  apply endpoint_minimum_of_dense_rows (scale := (n - 3).factorial) hn
    (Nat.factorial_pos _) _ _ hα hα₂ hx₀ hx₁
  · intro k hk
    rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  · intro i hi
    exact checkRow_sound (fun j hj ↦ read_tabulate _ (by omega))
      (List.all_eq_true.mp h i (List.mem_range.mpr hi))

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
